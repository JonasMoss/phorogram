/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Independence/InfinitePi.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.DisjointBlocks

public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- The coordinates of a sample from the power `Measure.infinitePi fun _ => μ` of a probability
law `μ` are identically distributed, each with law `μ`. -/
theorem identDistrib_eval_infinitePi {ι β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (i j : ι) :
    IdentDistrib (fun x : ι → β => x i) (fun x => x j) (Measure.infinitePi fun _ => μ)
      (Measure.infinitePi fun _ => μ) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable, by
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- The coordinates of a product sample are independent under the product probability law. -/
theorem iIndepFun_eval_infinitePi (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)] :
    iIndepFun (fun i (x : ∀ j, α j) => x i) (Measure.infinitePi P) :=
  iIndepFun_infinitePi (X := fun i : ι => (id : α i → α i)) fun _ => measurable_id

end TauCeti.Probability
