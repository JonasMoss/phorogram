module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.FunctionalLimit.BrokenLine
import PaperLib.Probability.FunctionalLimit.MarginalConvergence
import PaperLib.Probability.FunctionalLimit.WalkTightness
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-! # Weak convergence of the interpolated walk

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1. The tightness
and finite-dimensional limits in PaperLib identify every subsequential
limit with the same Wiener law. This supplies convergence in the uniform
topology for the whole sequence, including the centered Poisson walk.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}

/-- The broken-line partial sums divided by the square root of the number
of steps converge in law on C([0,1]) for every finite variance. -/
theorem donsker_tendsto_of_variance (hi : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (h₂ : MemLp (X 0) 2 P) (h₀ : P[X 0] = 0)
    {v : ℝ≥0} (hv : Var[X 0; P] = v) :
    Tendsto (fun n : ℕ => (P.map (donskerWalk n X)).toProbabilityMeasure)
      atTop (𝓝 (wienerMeasure v)) := by
  let law := fun n : ℕ => (P.map (donskerWalk n X)).toProbabilityMeasure
  have hc : IsCompact (closure (range law)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply (isTightMeasureSet_range_map_donskerWalk hi hid h₂ h₀).subset
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨W,_,ms,hms,hw⟩ := hc.isSeqCompact (x := law ∘ ns)
    (fun n => subset_closure (mem_range_self (ns n)))
  refine ⟨ms,?_⟩
  suffices W = wienerMeasure v by rwa [← this]
  apply ProbabilityMeasure.toMeasure_injective
  refine IsWienerMeasure.eq_of_isWienerMeasure (isWienerMeasure_iff.mpr ?_)
    (isWienerMeasure_wienerMeasure v)
  intro J
  have hcont := ProbabilityMeasure.continuous_map_of_measurable
    (ContinuousMap.continuous_evalFinset (E := ℝ) J) (ContinuousMap.measurable_evalFinset J)
  have h₁ := (hcont.tendsto W).comp hw
  have hlim := (tendsto_map_evalFinset_donskerWalk_of_variance hi hid h₂ h₀ hv J).comp
    (hns.comp hms.tendsto_atTop)
  refine congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h₁ (hlim.congr' ?_))
  refine Eventually.of_forall fun n => ProbabilityMeasure.toMeasure_injective ?_
  exact (AEMeasurable.map_map_of_aemeasurable
    (ContinuousMap.measurable_evalFinset J).aemeasurable
    (aemeasurable_donskerWalk (n := ns (ms n)) (fun j => (hid j).aemeasurable_fst))).symm

/-- Unit-variance form for the compensated Poisson counts. -/
theorem donsker_tendsto (hi : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (h₂ : MemLp (X 0) 2 P) (h₀ : P[X 0] = 0)
    (hv : Var[X 0; P] = 1) :
    Tendsto (fun n : ℕ => (P.map (donskerWalk n X)).toProbabilityMeasure)
      atTop (𝓝 (wienerMeasure 1)) :=
  donsker_tendsto_of_variance hi hid h₂ h₀ (v := 1) (by simpa using hv)

end OracleCount.GridCone
