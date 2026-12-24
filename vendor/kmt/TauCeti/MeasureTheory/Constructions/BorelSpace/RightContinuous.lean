/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/MeasureTheory/Constructions/BorelSpace/RightContinuous.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Topology.Order.LeftRight

public section

open Set

open scoped ENNReal

namespace MeasureTheory

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- The running supremum `⨆ t ≤ T, Y t ω` of an `ℝ≥0∞`-valued process whose paths are almost
surely right-continuous before `T` agrees almost everywhere with the supremum over a single
countable set of times `≤ T`. -/
theorem exists_countable_subset_Iic_iSup_ae_eq {Y : ι → Ω → ℝ≥0∞} {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ Y u ω) (Ioi t) t) :
    ∃ S : Set ι, S.Countable ∧ S ⊆ Iic T ∧
      (fun ω ↦ ⨆ t ≤ T, Y t ω) =ᵐ[μ] fun ω ↦ ⨆ t ∈ S, Y t ω := by
  obtain ⟨S, hSc, hST, hS⟩ :=
    TopologicalSpace.exists_countable_subset_Iic_biSup_eq (α := ℝ≥0∞) T
  exact ⟨S, hSc, hST, hcont.mono fun _ hω ↦ (hS hω).symm⟩

/-- The running supremum `⨆ t ≤ T, Y t ω` of an `ℝ≥0∞`-valued process with almost everywhere
measurable values on `(-∞, T]` and almost surely right-continuous paths before `T` is almost
everywhere measurable. -/
theorem aemeasurable_iSup_le {Y : ι → Ω → ℝ≥0∞} {T : ι}
    (hY : ∀ t ≤ T, AEMeasurable (Y t) μ)
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ Y u ω) (Ioi t) t) :
    AEMeasurable (fun ω ↦ ⨆ t ≤ T, Y t ω) μ := by
  obtain ⟨S, hSc, hST, hae⟩ := exists_countable_subset_Iic_iSup_ae_eq hcont
  have := hSc.to_subtype
  refine (AEMeasurable.iSup fun s : S ↦ hY s (hST s.property)).congr ?_
  filter_upwards [hae] with ω hω
  rw [hω, iSup_subtype']

/-- The running maximum `sup_{t ≤ T} X_t` of a process whose values `X_t` are almost everywhere
measurable and whose paths are almost surely right-continuous before `T` is almost everywhere
measurable: it agrees almost everywhere with the supremum over a countable set of times. -/
theorem aemeasurable_iSup_le_ofReal {X : ι → Ω → ℝ} (hX : ∀ t, AEMeasurable (X t) μ) {T : ι}
    (hcont : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Ioi t) t) :
    AEMeasurable (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (X t ω)) μ :=
  aemeasurable_iSup_le (fun t _ ↦ (hX t).ennreal_ofReal) <| hcont.mono fun _ hω t ht ↦
    ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt (hω t ht)

end MeasureTheory
