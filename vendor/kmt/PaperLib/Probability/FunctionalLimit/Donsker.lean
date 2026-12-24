/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Modified: excerpt of google-deepmind/formal-papers, PaperLib/Probability/FunctionalLimit/Donsker.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import PaperLib.Probability.FunctionalLimit.BrownianGluing
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactness.Lindelof
import PaperLib.Probability.FunctionalLimit.MarginalConvergence
import PaperLib.Probability.FunctionalLimit.WalkTightness
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Independence.InfinitePi

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section WienerExistence

private lemma iid_sqrt_mul_infinitePi_gaussianReal (v : ℝ≥0) :
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ √(v : ℝ) * ω k
    iIndepFun X P₀ ∧ (∀ k, IdentDistrib (X k) (X 0) P₀ P₀) ∧
      MemLp (X 0) 2 P₀ ∧ P₀[X 0] = 0 ∧ Var[X 0; P₀] = v := by
  intro P₀ X
  have hmp0 : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) P₀ (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) 0
  have hindep : iIndepFun X P₀ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ gaussianReal 0 1).comp
      (fun _ x ↦ √(v : ℝ) * x) fun _ ↦ measurable_const_mul _
  have hident (k : ℕ) : IdentDistrib (X k) (X 0) P₀ P₀ :=
    ((gaussianReal 0 1).identDistrib_eval_infinitePi k 0).comp (measurable_const_mul √(v : ℝ))
  have hL2 : MemLp (X 0) 2 P₀ :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp0).const_mul √(v : ℝ)
  have hmean : P₀[X 0] = 0 := by
    dsimp only [X]
    rw [integral_const_mul]
    have hmap : ∫ x, x ∂P₀.map (fun ω : ℕ → ℝ ↦ ω 0) = ∫ ω, ω 0 ∂P₀ :=
      integral_map (measurable_pi_apply 0).aemeasurable measurable_id'.aestronglyMeasurable
    rw [← hmap, hmp0.map_eq, integral_id_gaussianReal, mul_zero]
  have hvar : Var[X 0; P₀] = v := by
    dsimp only [X]
    have hvar0 : Var[fun ω : ℕ → ℝ ↦ ω 0; P₀] = 1 := by
      simpa only [id_eq, variance_id_gaussianReal, NNReal.coe_one] using
        hmp0.variance_fun_comp (f := id) measurable_id'.aemeasurable
    rw [variance_const_mul, hvar0, mul_one, Real.sq_sqrt v.coe_nonneg]
  exact ⟨hindep, hident, hL2, hmean, hvar⟩

/-- **Existence and uniqueness of variance-`v` Wiener probability measure.**
For every `v : ℝ≥0`, there exists a unique `W : ProbabilityMeasure C(unitInterval, ℝ)` whose
pushforward along `ContinuousMap.evalFinset J` equals `wienerFDD v J` for every `J`. -/
theorem existsUnique_wienerMeasure (v : ℝ≥0) :
    ∃! W : ProbabilityMeasure C(unitInterval, ℝ),
      ∀ J : Finset unitInterval,
        (W : Measure C(unitInterval, ℝ)).map (ContinuousMap.evalFinset J) = wienerFDD v J := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ √(v : ℝ) * ω k
  obtain ⟨hindep, hident, hL2, hmean, hvar⟩ := iid_sqrt_mul_infinitePi_gaussianReal v
  let Ps : ℕ → ProbabilityMeasure C(unitInterval, ℝ) :=
    fun n ↦ (P₀.map (donskerWalk n X)).toProbabilityMeasure
  have hTight : IsTightMeasureSet {(μ : Measure C(unitInterval, ℝ)) | μ ∈ Set.range Ps} := by
    refine (isTightMeasureSet_range_map_donskerWalk hindep hident hL2 hmean).subset ?_
    rintro - ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
  obtain ⟨W, -, φ, hφ, hlim⟩ :=
    (isCompact_closure_of_isTightMeasureSet hTight).isSeqCompact
      fun n ↦ subset_closure (mem_range_self n)
  have hW_fdd : ∀ J : Finset unitInterval,
      (W : Measure C(unitInterval, ℝ)).map (ContinuousMap.evalFinset J) = wienerFDD v J := by
    intro J
    have hpush_W := ((ProbabilityMeasure.continuous_map_of_measurable
      (ContinuousMap.continuous_evalFinset J)
      (ContinuousMap.measurable_evalFinset J)).tendsto W).comp hlim
    have hpush_fdd :=
      (tendsto_map_evalFinset_donskerWalk_of_variance hindep hident hL2 hmean hvar J).comp
        hφ.tendsto_atTop
    have hseq_eq : ((fun μ : ProbabilityMeasure C(unitInterval, ℝ) ↦
        μ.map (ContinuousMap.evalFinset J)) ∘ Ps ∘ φ) =
        fun k ↦ ⟨P₀.map (ContinuousMap.evalFinset J ∘ donskerWalk (φ k) X), inferInstance⟩ := by
      ext1 k
      refine ProbabilityMeasure.toMeasure_injective ?_
      change (P₀.map (donskerWalk (φ k) X)).map (ContinuousMap.evalFinset J) =
        P₀.map (ContinuousMap.evalFinset J ∘ donskerWalk (φ k) X)
      exact AEMeasurable.map_map_of_aemeasurable
        (ContinuousMap.measurable_evalFinset J).aemeasurable
        (aemeasurable_donskerWalk fun j ↦ (hident j).aemeasurable_fst)
    rw [hseq_eq] at hpush_W
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hpush_W hpush_fdd)
  refine ⟨W, hW_fdd, fun W' hW' ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  exact (isWienerMeasure_iff.mpr hW').eq_of_isWienerMeasure (isWienerMeasure_iff.mpr hW_fdd)

/-- Centered variance-`v` Wiener probability measure on `C(unitInterval, ℝ)`, uniquely
characterized by `(wienerMeasure v).map (ContinuousMap.evalFinset J) = wienerFDD v J`. -/
noncomputable def wienerMeasure (v : ℝ≥0) : ProbabilityMeasure C(unitInterval, ℝ) :=
  (existsUnique_wienerMeasure v).choose

/-- Standard unit-variance Wiener probability measure `wienerMeasure 1` on `C(unitInterval, ℝ)`. -/
noncomputable abbrev stdWienerMeasure : ProbabilityMeasure C(unitInterval, ℝ) :=
  wienerMeasure 1

/-- `wienerMeasure v` satisfies `IsWienerMeasure v` as a Borel measure on `C(unitInterval, ℝ)`. -/
theorem isWienerMeasure_wienerMeasure (v : ℝ≥0) :
    IsWienerMeasure v (wienerMeasure v : Measure C(unitInterval, ℝ)) :=
  isWienerMeasure_iff.mpr (existsUnique_wienerMeasure v).choose_spec.1

end WienerExistence

section StandardBrownianMotion

/-- Countable product of `stdWienerMeasure` on `ℕ → C(unitInterval, ℝ)`, serving as the canonical
probability measure for `gluedWienerProcess`. -/
noncomputable def stdWienerInfinitePi : Measure (ℕ → C(unitInterval, ℝ)) :=
  Measure.infinitePi fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))

/-- Definitional expansion of `ProbabilityTheory.stdWienerInfinitePi`. -/
theorem stdWienerInfinitePi_def :
    stdWienerInfinitePi =
      Measure.infinitePi fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by rfl

/-- `stdWienerInfinitePi` is a probability measure on `ℕ → C(unitInterval, ℝ)`. -/
instance isProbabilityMeasure_stdWienerInfinitePi : IsProbabilityMeasure stdWienerInfinitePi := by
  rw [stdWienerInfinitePi_def]; infer_instance

/-- Under `stdWienerInfinitePi`, `gluedWienerProcess` is a standard real Brownian motion on
`ℝ≥0`. -/
theorem isBrownianReal_gluedWienerProcess :
    IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
  (isWienerMeasure_wienerMeasure 1).isBrownianReal_gluedWienerProcess

end StandardBrownianMotion

end ProbabilityTheory
