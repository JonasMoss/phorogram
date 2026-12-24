/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/MeasureTheory/Measure/Tight/ContinuousMap.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Topology.ContinuousMap.Ascoli

public section

open Filter MeasureTheory Metric Set Topology

open scoped ENNReal NNReal

variable {α X : Type*} [PseudoMetricSpace α] [PseudoMetricSpace X]
  [MeasurableSpace C(α, X)] {S : Set (Measure C(α, X))}

/-- **A tight set of laws of curves has a uniform modulus of continuity in probability.** If `S`
is a tight set of measures on `C(α, X)`, then for all `η, ε > 0` there is `δ > 0` such that, for
every `P ∈ S`, the curves with two times closer than `δ` at which their values are at least `η`
apart have `P`-measure at most `ε`. -/
theorem MeasureTheory.IsTightMeasureSet.exists_measure_continuity_modulus_le
    [CompactSpace α] (hS : IsTightMeasureSet S) :
    ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S,
      P {γ | ∃ s t, dist s t < δ ∧ η ≤ dist (γ s) (γ t)} ≤ ε := by
  intro η hη ε hε
  obtain ⟨K, hK, hKS⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS ε hε
  -- A compact set of curves is uniformly equicontinuous, so it misses the bad event.
  obtain ⟨δ, hδ, hKδ⟩ := Metric.uniformEquicontinuous_iff.mp
    (CompactSpace.uniformEquicontinuous_of_equicontinuous
      hK.equicontinuous) η hη
  refine ⟨δ, hδ, fun P hP ↦ (measure_mono ?_).trans (hKS P hP)⟩
  rintro γ ⟨s, t, hst, hle⟩ hγK
  exact (hKδ s t hst ⟨γ, hγK⟩).not_ge hle

namespace TauCeti

variable [MeasurableSpace X] [BorelSpace X] [OpensMeasurableSpace C(α, X)] {D : Set α}

/-- **Tightness criterion for laws of curves.** Let `α` be a Lindelöf pseudometric space, `X` a
complete pseudometric space, and `D ⊆ α` dense. A set `S` of measures on `C(α, X)` is tight if its
time marginals at the times of `D` are tight and it satisfies a uniform modulus of continuity in
probability: for all `η, ε > 0` there is `δ > 0` such that, for every `P ∈ S`, the curves with two
times closer than `δ` at which their values are at least `η` apart have `P`-measure at most `ε`. -/
theorem isTightMeasureSet_of_map_eval_of_continuity_modulus [LindelofSpace α]
    [CompleteSpace X]
    (hD : Dense D)
    (h_eval : ∀ t ∈ D, IsTightMeasureSet ((fun P : Measure C(α, X) ↦ P.map fun γ ↦ γ t) '' S))
    (h_mod : ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S,
      P {γ | ∃ s t, dist s t < δ ∧ η ≤ dist (γ s) (γ t)} ≤ ε) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨T, hTD, hTc, hT⟩ := hD.exists_countable_dense_subset
  have : Countable T := hTc.to_subtype
  -- Split the budget `ε` over the oscillation scales `1 / (k + 1)` and the times of `T`.
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' (ℕ ⊕ T)
  choose δ hδpos hδ using fun k : ℕ ↦
    h_mod (1 / (k + 1)) Nat.one_div_pos_of_nat (ε' (.inl k)) (by exact_mod_cast hε'pos _)
  choose Q hQ hQS using fun t : T ↦ isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (h_eval t (hTD t.property)) (ε' (.inr t)) (by exact_mod_cast hε'pos _)
  -- The bad events: oscillating at scale `1 / (k + 1)`, or leaving `Q t` at time `t`.
  set B : ℕ ⊕ T → Set C(α, X) := Sum.elim
    (fun k ↦ {γ | ∃ s t, dist s t < δ k ∧ 1 / (k + 1 : ℝ) ≤ dist (γ s) (γ t)})
    (fun t ↦ (fun γ : C(α, X) ↦ γ t) ⁻¹' (Q t)ᶜ) with hB
  refine ⟨closure (⋃ i, B i)ᶜ, ?_, fun P hP ↦ ?_⟩
  · refine ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded hT ?_ ?_
    · refine (Metric.uniformEquicontinuous_iff.mpr fun e he ↦ ?_).equicontinuous
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
      refine ⟨δ k, hδpos k, fun s t hst γ ↦ ?_⟩
      have hγ : γ.val ∉ B (.inl k) := fun h ↦ γ.property (mem_iUnion.mpr ⟨_, h⟩)
      simp only [hB, Sum.elim_inl, mem_ofPred_eq, not_exists, not_and, not_le] at hγ
      exact (hγ s t hst).trans hk
    · intro t ht
      refine (hQ ⟨t, ht⟩).totallyBounded.subset ?_
      rintro _ ⟨γ, hγ, rfl⟩
      by_contra h
      exact hγ (mem_iUnion.mpr ⟨.inr ⟨t, ht⟩, h⟩)
  · calc P (closure (⋃ i, B i)ᶜ)ᶜ ≤ P (⋃ i, B i) :=
          measure_mono (compl_subset_comm.mp subset_closure)
      _ ≤ ∑' i, P (B i) := measure_iUnion_le B
      _ ≤ ∑' i, (ε' i : ℝ≥0∞) := tsum_le_tsum fun i ↦ ?_
      _ ≤ ε := hε'sum.le
    rcases i with k | t
    · exact hδ k P hP
    · exact (Measure.le_map_apply (continuous_eval_const (t : α)).aemeasurable
        _).trans (hQS t _ ⟨P, hP, rfl⟩)

/-- **Characterization of tight laws of curves.** Let `X` be a complete metric space and `D ⊆ α`
dense. A set `S` of measures on `C(α, X)` is tight if and only if its time marginals at the times
of `D` are tight and it satisfies a uniform modulus of continuity in probability. -/
theorem isTightMeasureSet_iff_map_eval_and_continuity_modulus [CompactSpace α]
    [CompleteSpace X] [T2Space X]
    (hD : Dense D) :
    IsTightMeasureSet S ↔
      (∀ t ∈ D, IsTightMeasureSet ((fun P : Measure C(α, X) ↦ P.map fun γ ↦ γ t) '' S)) ∧
        ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S,
          P {γ | ∃ s t, dist s t < δ ∧ η ≤ dist (γ s) (γ t)} ≤ ε :=
  ⟨fun hS ↦ ⟨fun t _ ↦ hS.map (continuous_eval_const t),
      hS.exists_measure_continuity_modulus_le⟩,
    fun h ↦ isTightMeasureSet_of_map_eval_of_continuity_modulus hD h.1 h.2⟩

end TauCeti
