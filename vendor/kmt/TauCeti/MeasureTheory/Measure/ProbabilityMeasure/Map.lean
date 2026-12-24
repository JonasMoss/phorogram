/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/MeasureTheory/Measure/ProbabilityMeasure/Map.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace MeasureTheory.ProbabilityMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [OpensMeasurableSpace Y]

/-- A continuous measurable map induces a continuous pushforward of probability measures for
the weak topologies, even when the target's measurable space is finer than its Borel space. -/
@[fun_prop]
lemma continuous_map_of_measurable {f : X → Y} (hf : Continuous f) (hm : Measurable f) :
    Continuous (fun μ : ProbabilityMeasure X ↦ μ.map f) := by
  rw [continuous_iff_forall_continuous_lintegral]
  intro g
  simpa [lintegral_map (by fun_prop : Measurable fun y ↦ (g y : ENNReal)) hm]
    using continuous_lintegral_boundedContinuousFunction (g.compContinuous ⟨f, hf⟩)

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

open TopologicalSpace

variable {T X Y : Type*} [TopologicalSpace T] [SecondCountableTopology T] [PseudoMetrizableSpace T]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

open Filter Topology

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

variable {T Ω E : Type*} [TopologicalSpace T] [SequentialSpace T] [MeasurableSpace Ω]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

open Filter Topology

variable {ι S S' : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [HasOuterApproxClosed S] [TopologicalSpace S'] {L : Filter ι} {P : ι → ProbabilityMeasure S}
  {Q : ProbabilityMeasure S} {h : S → S'}

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

end MeasureTheory.ProbabilityMeasure
