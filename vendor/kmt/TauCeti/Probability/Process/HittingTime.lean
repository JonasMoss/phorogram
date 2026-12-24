/-
Copyright (c) 2026 Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Authors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Process/HittingTime.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import TauCeti.Topology.Order.LeftRight

public section

open Filter Set Metric MeasureTheory ProbabilityTheory

open scoped ENNReal Topology

namespace ProbabilityTheory.Indistinguishable

end ProbabilityTheory.Indistinguishable

namespace MeasureTheory

end MeasureTheory

variable {Ω ι E : Type*} [ConditionallyCompleteLinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι]

namespace IsClosed

variable [TopologicalSpace E] {X : ι → Ω → E} {s : Set E} {a t : ι} {ω : Ω}

/-- A right-continuous path attains its first entrance into a closed set whenever that entrance is
finite. The returned time is at least the declared starting time. -/
theorem exists_hittingAfter_eq_of_isRightContinuous (hs : IsClosed s)
    (hX : IsRightContinuous (X · ω)) (hfinite : Function.hittingAfter (X · ω) s a ≠ ⊤) :
    ∃ u : ι, Function.hittingAfter (X · ω) s a = u ∧ a ≤ u ∧ X u ω ∈ s := by
  classical
  have hex : ∃ u, a ≤ u ∧ X u ω ∈ s := by
    by_contra h
    exact hfinite (Function.hittingAfter_eq_top_iff.mpr (by simpa using h))
  let A := {u | a ≤ u ∧ X u ω ∈ s}
  have hne : A.Nonempty := hex
  have hbdd : BddBelow A := ⟨a, fun _ hu ↦ hu.1⟩
  let u₀ := sInf A
  refine ⟨u₀, by simp [Function.hittingAfter_def, hex, A, u₀], le_csInf hne fun _ hu ↦ hu.1, ?_⟩
  by_cases hmem : u₀ ∈ A
  · exact hmem.2
  · have hA_sub : A ⊆ Ioi u₀ := fun v hv ↦
      lt_of_le_of_ne (csInf_le hbdd hv) fun h ↦ hmem (h ▸ hv)
    have : (𝓝[A] u₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hne hbdd)
    exact hs.mem_of_tendsto ((hX u₀).mono_left (nhdsWithin_mono u₀ hA_sub))
      (eventually_nhdsWithin_of_forall fun _ hv ↦ hv.2)

/-- For a right-continuous path and a closed target, entrance by time `t` means that an actual hit
occurs between the starting time and `t`, including both endpoints. -/
theorem hittingAfter_le_iff_of_isRightContinuous (hs : IsClosed s)
    (hX : IsRightContinuous (X · ω)) :
    Function.hittingAfter (X · ω) s a ≤ t ↔ ∃ u ∈ Icc a t, X u ω ∈ s := by
  constructor
  · intro h
    obtain ⟨u, hu, hau, hus⟩ := hs.exists_hittingAfter_eq_of_isRightContinuous hX
      (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    exact ⟨u, ⟨hau, WithTop.coe_le_coe.mp (hu ▸ h)⟩, hus⟩
  · rintro ⟨u, hu, hus⟩
    exact (Function.hittingAfter_le_of_mem hu.1 hus).trans (WithTop.coe_le_coe.mpr hu.2)

end IsClosed

namespace IsRightContinuous

end IsRightContinuous

namespace MeasureTheory

section Stopping

variable [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology ι] [CompactIccSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  {X : ι → Ω → E} {s : Set E}

/-- Closed-set entrance of an everywhere-continuous adapted process is a stopping time
on an arbitrary filtration. Neither right continuity nor completeness is required. -/
theorem Adapted.isStoppingTime_hittingAfter_of_isClosed (hX : Adapted ℱ X)
    (hc : ∀ ω, Continuous (X · ω)) (hs : IsClosed s) (a : ι) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) s a) := by
  classical
  intro t
  by_cases hat : a ≤ t
  · let K := Icc a t
    have hK : K.Nonempty := nonempty_Icc.mpr hat
    let : Nonempty K := hK.to_subtype
    have hcont (ω : Ω) : Continuous (fun u : K ↦ infEDist (X u ω) s) :=
      continuous_infEDist.comp ((hc ω).comp continuous_subtypeVal)
    have hm : @Measurable Ω ℝ≥0∞ (ℱ t) _
        (fun ω ↦ ⨅ u : K, infEDist (X u ω) s) := by
      have hm' : @Measurable Ω ℝ≥0∞ (ℱ t) _
          (⨅ u : K, fun ω ↦ infEDist (X u ω) s) := by
        apply measurable_iInf_of_upperSemicontinuous
        · intro u
          exact continuous_infEDist.measurable.comp
            ((hX u).mono (ℱ.mono u.property.2) le_rfl)
        · exact fun ω ↦ (hcont ω).upperSemicontinuous
      convert hm' using 1
      exact funext fun ω ↦ (iInf_apply (f := fun (u : K) ω ↦
        infEDist (X u ω) s) (a := ω)).symm
    convert hm (measurableSet_singleton 0) using 1
    ext ω
    rw [mem_ofPred_eq, hs.hittingAfter_le_iff_of_isRightContinuous (hc ω).isRightContinuous]
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, hus⟩
      exact le_antisymm ((iInf_le _ (⟨u, hu⟩ : K)).trans_eq
        (infEDist_zero_of_mem hus)) bot_le
    · intro hz
      obtain ⟨u, _, hmin⟩ := isCompact_univ.exists_isMinOn
        (Set.univ_nonempty : (Set.univ : Set K).Nonempty) (hcont ω).continuousOn
      have hu : infEDist (X u ω) s = 0 := by
        apply le_antisymm _ bot_le
        exact (le_iInf fun v ↦ hmin (mem_univ v)).trans_eq hz
      exact ⟨u, u.property, (mem_iff_infEDist_zero_of_closed hs).mpr hu⟩
  · have heq : {ω | Function.hittingAfter (X · ω) s a ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq,
        hs.hittingAfter_le_iff_of_isRightContinuous (hc ω).isRightContinuous,
        mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun u hu _ ↦ hat (hu.1.trans hu.2)
    rw [heq]
    exact @MeasurableSet.empty Ω (ℱ t)

end Stopping

end MeasureTheory
