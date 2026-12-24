/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Topology/UniformSpace/Ascoli.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Topology.UniformSpace.Ascoli

public section

open Filter Set Topology

namespace EquicontinuousOn

end EquicontinuousOn

namespace EquicontinuousWithinAt

/-- Equicontinuity within `D` at a point `x` of the closure of `D` spreads total boundedness of
the values from the points of `D` to `x`. -/
theorem totallyBounded_range_eval {ι X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] {F : ι → X → Y} {D : Set X} {x : X}
    (hF : EquicontinuousWithinAt F D x) (hx : x ∈ closure D)
    (hFD : ∀ x ∈ D, TotallyBounded (range fun i ↦ F i x)) :
    TotallyBounded (range fun i ↦ F i x) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := comp_mem_uniformity_sets hU
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨x', hx', hx'D⟩ := ((hF V hV).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht, hcover⟩ := hFD x' hx'D V hV
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨y, hy, hiy⟩ := mem_iUnion₂.mp (hcover ⟨i, rfl⟩)
  exact mem_iUnion₂.mpr ⟨y, hy, hVU ⟨F i x', hx' i, hiy⟩⟩

end EquicontinuousWithinAt
