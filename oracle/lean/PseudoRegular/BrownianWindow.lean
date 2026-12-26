module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


/-- The increment from the left endpoint of a window, in unit time coordinates. -/
def brownianWindow (W : ℝ≥0 → Ω → ℝ) (a d : ℝ) (ω : Ω) : C(unitInterval, ℝ) := by
  classical
  exact if hc : Continuous (fun t => W t ω) then
    ⟨fun u => W (a+d*u.val).toNNReal ω - W a.toNNReal ω,
      (hc.comp (continuous_real_toNNReal.comp (continuous_const.add
        (continuous_const.mul continuous_subtypeVal)))).sub continuous_const⟩
    else 0

theorem brownianWindow_ae (h : IsBrownianReal W P) (a d : ℝ) :
    ∀ᵐ ω ∂P, ∀ u : unitInterval, brownianWindow W a d ω u =
      W (a+d*u.val).toNNReal ω - W a.toNNReal ω := by
  filter_upwards [h.cont] with ω hω u
  simp [brownianWindow, hω]

/-- Countably many evaluations recover the whole continuous path. -/
theorem dense_window_embedding : MeasurableEmbedding
    (fun f : C(unitInterval, ℝ) => fun n => f (denseSeq unitInterval n)) := by
  refine Continuous.measurableEmbedding (by fun_prop) ?_
  intro f g h
  exact DFunLike.coe_injective ((denseRange_denseSeq unitInterval).equalizer
    f.continuous g.continuous h)

theorem brownianWindow_meas (h : IsBrownianReal W P) (a d : ℝ) :
    AEMeasurable (brownianWindow W a d) P := by
  refine dense_window_embedding.aemeasurable_comp_iff.mp (AEMeasurable.of_eval fun n => ?_)
  let u := denseSeq unitInterval n
  refine ((h.aemeasurable (a+d*u.val).toNNReal).sub (h.aemeasurable a.toNNReal)).congr ?_
  filter_upwards [brownianWindow_ae h a d] with ω hω using (hω u).symm

/-- A measurable version for product-law constructions. -/
def windowMk (h : IsBrownianReal W P) (a d : ℝ) : Ω → C(unitInterval, ℝ) :=
  (brownianWindow_meas h a d).mk _

theorem windowMk_meas (h : IsBrownianReal W P) (a d : ℝ) : Measurable (windowMk h a d) :=
  (brownianWindow_meas h a d).measurable_mk

theorem windowMk_ae (h : IsBrownianReal W P) (a d : ℝ) :
    ∀ᵐ ω ∂P, ∀ u : unitInterval, windowMk h a d ω u =
      W (a+d*u.val).toNNReal ω - W a.toNNReal ω := by
  filter_upwards [(brownianWindow_meas h a d).ae_eq_mk,brownianWindow_ae h a d] with ω he hω u
  rw [windowMk, ← he]
  exact hω u

end OracleCount.PseudoRegular
