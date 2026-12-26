module

public import RegularSecond.Aggregate.Unit

/-! # A sufficient stability event for the empirical rule -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

/-- The auxiliary score is allowed to prefer a rival. Compare its gap to
the auxiliary mass times the loss gap. All scores here are unnormalized. -/
def Stable (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∃ m ∈ menu n, 0 < m ∧ (∀ k, 0 < k → k ≠ m → lossAt f m X < lossAt f k X) ∧
    ∃ δ A : ℝ, 0 < δ ∧ 0 ≤ A ∧ ∀ k ∈ menu n, k ≠ m →
      δ ≤ lossAt f k X - lossAt f m X ∧
      (∀ c ∈ resolutions, δ ≤ splineCrit (cells n c) k X - splineCrit (cells n c) m X) ∧
      |auxiliary n k X - auxiliary n m X - A * (lossAt f k X - lossAt f m X)| <
        ((∑ c ∈ resolutions, globalWeight n X c) + A) * δ

theorem stable_finds {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} (h : Stable f X) :
    FindsBest f (empiricalUnit n) X := by
  obtain ⟨m, hm, hm0, hl, δ, A, _, hA, hb⟩ := h
  refine ⟨m, hm, hm0, ?_, hl⟩
  intro k hk hne
  obtain ⟨hd, hs, he⟩ := hb k hk hne
  have lower : (∑ c ∈ resolutions, globalWeight n X c) * δ ≤
      globalScore n k X - globalScore n m X := by
    unfold globalScore mix
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hs c hc) (by unfold globalWeight; dsimp; positivity)
  have haux := (abs_lt.mp he).1
  rw [add_mul] at haux
  unfold empiricalUnit
  linarith only [lower, haux, mul_le_mul_of_nonneg_left hd hA]

theorem empiricalUnit_exact_of_stable {f : ℝ → ℝ}
    (h : Tendsto (fun n : ℕ => sampleLaw f n {X | ¬ Stable f X}) atTop (𝓝 0)) :
    Exact f empiricalUnit := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) (.of_forall fun _ => ?_)
  exact measure_mono fun _ bad good => bad (stable_finds good)

end OracleCount.RegularSecond.Aggregate
