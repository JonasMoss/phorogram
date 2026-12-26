module

public import Mathlib

/-!
# Null sets from comparison

If a set of samples does not contain two samples of which one lies strictly to the right of the
other in every coordinate, then it is a null set. No measurability is needed: the set lies in the
frontier of an upper set.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace UniqueKnots

/-- **No two comparable samples.** -/
theorem null_of_no_shift {n : ℕ} {E : Set (Fin n → ℝ)}
    (h : ∀ x ∈ E, ∀ y ∈ E, ¬ ∀ i, x i < y i) : volume E = 0 := by
  refine measure_mono_null (fun x hx => ?_) (upperClosure E).upper.null_frontier
  refine ⟨subset_closure (subset_upperClosure hx), fun hi => ?_⟩
  have hc : Tendsto (fun t : ℝ => fun i => x i - t) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => fun i => x i - t := by fun_prop
    have := this.tendsto 0
    simp only [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, t0⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 hi)).and
    self_mem_nhdsWithin).exists
  obtain ⟨e, he, hle⟩ := mem_upperClosure.1 ht
  have t0 : 0 < t := t0
  exact h e he x hx fun i => (hle i).trans_lt (by simpa using t0)

end UniqueKnots
