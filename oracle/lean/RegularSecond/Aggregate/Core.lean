module

public import RegularSecond.GoalsLineExact

/-! # Exact selection by sample-dependent finite ensembles -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {ι : Type} {f : ℝ → ℝ}

abbrev Score := ∀ n : ℕ, ℕ → (Fin n → ℝ) → ℝ
abbrev Weight (ι : Type) := ∀ n : ℕ, (Fin n → ℝ) → ι → ℝ

def mix (s : Finset ι) (C : ι → Score) (w : Weight ι) : Score :=
  fun n m X => ∑ i ∈ s, w n X i * C i n m X

def Exact (f : ℝ → ℝ) (C : Score) : Prop :=
  Tendsto (fun n : ℕ => sampleLaw f n {X | ¬ FindsBest f (C n) X}) atTop (𝓝 0)

/-- A finite union bound suffices even when the weights inspect the entire sample.
They need only be shared across candidate bin counts. -/
theorem exact_mix (s : Finset ι) (C : ι → Score) (w : Weight ι)
    (hw : ∀ n X, (∀ i ∈ s, 0 ≤ w n X i) ∧ ∃ i ∈ s, 0 < w n X i)
    (hc : ∀ i ∈ s, Exact f (C i)) : Exact f (mix s C w) := by
  have hsum := tendsto_finsetSum s fun i hi => (show Tendsto
    (fun n : ℕ => sampleLaw f n {X | ¬ FindsBest f (C i n) X}) atTop (𝓝 0) from hc i hi)
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => zero_le) (.of_forall fun n => ?_)
  refine (measure_mono ?_).trans (measure_biUnion_finset_le s
    (fun i => {X | ¬ FindsBest f (C i n) X}))
  intro X hX
  by_contra h
  have good (i) (hi : i ∈ s) : FindsBest f (C i n) X := by
    by_contra bad
    exact h (mem_iUnion₂.mpr ⟨i, hi, bad⟩)
  obtain ⟨hn, a, ha, hp⟩ := hw n X
  obtain ⟨m, hm, hm0, _, hl⟩ := good a ha
  apply hX
  refine ⟨m, hm, hm0, ?_, hl⟩
  intro k hk hne
  have less (i) (hi : i ∈ s) : C i n m X < C i n k X := by
    obtain ⟨j, _, hj, hjc, hjl⟩ := good i hi
    have eq : j = m := by
      by_contra ne
      exact (hl j hj ne).not_ge (hjl m hm0 (Ne.symm ne)).le
    subst j
    exact hjc k hk hne
  exact Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (less i hi).le (hn i hi))
    ⟨a, ha, mul_lt_mul_of_pos_left (less a ha) hp⟩

end OracleCount.RegularSecond.Aggregate
