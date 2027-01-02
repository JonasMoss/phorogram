module
public import GridCounts.ConeWeakTrial
public import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Tactic

/-! # Identify the functional limit with the Brownian trial window

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The first segment of
the glued Wiener process is the first coordinate path almost surely.
This identifies the unit path law used by Donsker's theorem. Brownian
scaling then gives the increment law on every fixed trial window.
-/

open Set Filter MeasureTheory ProbabilityTheory Real OracleCount.PseudoRegular
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)

private theorem first_coordinate : MeasurePreserving (fun ω : ℕ → Path => ω 0)
    stdWienerInfinitePi (wienerMeasure 1 : Measure Path) := by
  rw [stdWienerInfinitePi_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℕ => (wienerMeasure 1 : Measure Path)) 0

private theorem glued_first :
    ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : unitInterval,
      ω 0 t = gluedWienerProcess t.val.toNNReal ω := by
  have hz : HasLaw (fun ω : ℕ → Path => ω 0 0) (Measure.dirac 0) stdWienerInfinitePi := by
    have h := ((isWienerMeasure_wienerMeasure 1).hasLaw_eval 0).comp first_coordinate.hasLaw
    change HasLaw _ (gaussianReal 0 (1 * (0:ℝ≥0))) _ at h
    simpa only [Function.comp_def, mul_zero, gaussianReal_zero_var] using h
  filter_upwards [hz.ae_eq_of_dirac] with ω hω t
  have ht : t.val.toNNReal ∈ Icc ((0:ℕ) : ℝ≥0) ((0:ℕ)+1 : ℝ≥0) := by
    simp only [Nat.cast_zero,zero_add,mem_Icc]
    exact ⟨zero_le, by exact_mod_cast (show (t.val.toNNReal:ℝ) ≤ 1 by
      rw [Real.coe_toNNReal _ t.property.1]; exact t.property.2)⟩
  rw [gluedWienerProcess_eq_on_Icc 0 ht,Finset.range_zero,Finset.sum_empty,zero_add,hω,sub_zero]
  exact congrArg (ω 0) (Subtype.ext (by simp [Real.coe_toNNReal _ t.property.1]))

theorem windowProb_eq_wiener {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P) {D : ℝ} (hD : 0 < D) :
    windowProb h D = (wienerMeasure 1).map (fun f => √D • f) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ← first_coordinate.map_eq]
  exact segment_law h.toIsPreBrownianReal isBrownianReal_gluedWienerProcess.toIsPreBrownianReal
    (a := 0) le_rfl hD (windowMk_meas h 0 D).aemeasurable first_coordinate.measurable.aemeasurable
    (windowMk_ae h 0 D) glued_first

end OracleCount.GridCone
