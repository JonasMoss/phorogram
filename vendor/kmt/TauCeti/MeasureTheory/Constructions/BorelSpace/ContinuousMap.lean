/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

public section

open Set MeasureTheory TopologicalSpace

open scoped Topology

namespace ContinuousMap

/-- Evaluations on a dense subset generate the Borel sigma algebra of continuous maps, for a
second-countable locally compact domain and a second-countable regular codomain. -/
theorem borel_eq_iSup_comap_eval_of_dense {X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
    {D : Set X} (hD : Dense D) :
    borel C(X, Y) = ⨆ x ∈ D, (borel Y).comap (fun f : C(X, Y) ↦ f x) := by
  borelize Y
  refine le_antisymm ?_ (iSup₂_le fun x _ ↦ (measurable_eval (Y := Y) x).comap_le)
  rw [borel_eq_iSup_comap_eval]
  refine iSup_le fun x ↦ ?_
  let : MeasurableSpace C(X, Y) := ⨆ x ∈ D, (borel Y).comap (fun f : C(X, Y) ↦ f x)
  apply measurable_iff_comap_le.1
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (hD x)
  apply measurable_of_tendsto_metrizable (f := fun n f ↦ f (s n))
  · intro n
    exact (comap_measurable _).mono (le_iSup₂_of_le (s n) (hs n) le_rfl) le_rfl
  · exact tendsto_pi_nhds.2 fun f ↦ f.continuous.continuousAt.tendsto.comp hlim

end ContinuousMap

namespace TauCeti.BasedMap

variable {T E Ω : Type*} [TopologicalSpace T] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E] {t₀ : T} {x₀ : E}

variable [SecondCountableTopology T] [LocallyCompactSpace T]
  [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace Ω]

end TauCeti.BasedMap

namespace TauCeti

end TauCeti
