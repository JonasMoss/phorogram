module
public import Penalised.FastScanMinimum
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! The two radial bridges give a version of the conditional law of a
Wiener segment given its endpoint, minimum and minimizing time. -/

noncomputable section
@[expose] public section

namespace OracleCount.Penalised.Extreme.Fast.ScanConditional
open MeasureTheory ProbabilityTheory Filter
open ScanRebuild ScanMinimum ScanExtend ScanBessel OracleCount.Penalised.Local

variable {T : ℝ}

theorem fixed_meas (T : ℝ) (p : Mark) :
    Measurable (fun X => segment T (p,X)) :=
  (segment_meas T).comp measurable_prodMk_left

def K (T : ℝ) : Kernel Mark (Segment T) where
  toFun p := pairLaw.map fun X => segment T (p,X)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.map_apply (fixed_meas T _) hs]
    exact measurable_measure_prodMk_left (ν := pairLaw) ((segment_meas T) hs)

theorem K_apply (T : ℝ) (p : Mark) :
    K T p = pairLaw.map (fun X => segment T (p,X)) := rfl

instance (T : ℝ) : IsMarkovKernel (K T) where
  isProbabilityMeasure p := by
    constructor
    rw [K_apply,Measure.map_apply (fixed_meas T p) MeasurableSet.univ,
      Set.preimage_univ,measure_univ]

theorem joint_law (ht : 0 < T) :
    wiener.map (fun W => (data ht W, ScanExtend.restrict T W)) = marks T 0 ⊗ₘ K T := by
  have := marks_probability ht 0
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf ((data_meas ht).prodMk (restrict_meas T)),Measure.lintegral_compProd hf]
  refine (disintegrate ht (F := fun p w => f (p,w)) hf).trans ?_
  refine lintegral_congr fun p => ?_
  rw [K_apply]
  exact (lintegral_map (show Measurable (fun w => f (p,w)) from
    hf.comp measurable_prodMk_left) (fixed_meas T p)).symm

theorem conditional (ht : 0 < T) :
    K T =ᵐ[marks T 0] condDistrib (ScanExtend.restrict T) (data ht) wiener := by
  rw [← (data_law ht).map_eq]
  symm
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (data_meas ht) (restrict_meas T)
  rw [(data_law ht).map_eq]
  exact joint_law ht

end OracleCount.Penalised.Extreme.Fast.ScanConditional
