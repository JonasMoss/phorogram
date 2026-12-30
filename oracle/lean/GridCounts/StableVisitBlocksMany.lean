module
public import GridCounts.StableVisitBlockCount
import Mathlib.Tactic

/-! # Counting occupied blocks on at least half the prescribed scales

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count the scales on which a measurable cover of the exceptional event
occurs. Markov's inequality keeps the block bound independent of the
number of scales, and the same good scales work for every route and offset.
-/

open Real MeasureTheory Filter Finset
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem good_half {q : ℝ} {D : ℕ} (hD : 0 < D)
    (P : ℕ → Path × Path → Prop)
    (h : ∀ i < D, ∃ E : Set (Path × Path), lineLaw.real E ≤ q/2 ∧ ∀ p ∉ E, P i p) :
    ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
      ∃ I : Finset ℕ, I ⊆ range D ∧ (D:ℝ) ≤ 2*I.card ∧ ∀ i ∈ I, P i p := by
  choose! E he hp using h
  let F (i : ℕ) := toMeasurable lineLaw (E i)
  let g (i : ℕ) := (F i).indicator (fun _ => (1:ℝ))
  let V (p : Path × Path) := ∑ i ∈ range D, g i p
  have hi (i : ℕ) (_ : i ∈ range D) : Integrable (g i) lineLaw :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  have hiV : Integrable V lineLaw := integrable_finsetSum _ hi
  have hV (p : Path × Path) :
      V p = (((range D).filter fun i => p ∈ F i).card:ℝ) := by
    simp [V,g,Set.indicator]
  have hn : 0 ≤ᵐ[lineLaw] V := Filter.Eventually.of_forall fun p => by
    rw [Pi.zero_apply,hV]
    exact Nat.cast_nonneg _
  have hm : ∫ p, V p ∂lineLaw ≤ (D:ℝ)/2*q := by
    unfold V
    rw [integral_finsetSum _ hi]
    calc
      _ ≤ ∑ _i ∈ range D, q/2 := by
        refine sum_le_sum fun i h' => ?_
        refine (integral_indicator_one (μ := lineLaw) (measurableSet_toMeasurable _ (E i))).le.trans ?_
        rw [measureReal_def,measure_toMeasurable,← measureReal_def]
        exact he i (mem_range.mp h')
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
  refine ⟨{p | (D:ℝ)/2 ≤ V p},le_of_mul_le_mul_left
    ((mul_meas_ge_le_integral_of_nonneg hn hiV _).trans hm) (by positivity),?_⟩
  intro p h'
  have hlt : V p < (D:ℝ)/2 := not_le.mp h'
  rw [hV] at hlt
  refine ⟨(range D).filter (fun i => p ∉ F i), filter_subset _ _,?_,?_⟩
  · have hs := card_filter_add_card_filter_not (s := range D) (fun i => p ∈ F i)
    rw [card_range] at hs
    have hr := congrArg (fun n : ℕ => (n:ℝ)) hs
    simp only [Nat.cast_add] at hr
    linarith
  · intro i hi
    obtain ⟨hr,hf⟩ := mem_filter.mp hi
    exact hp i (mem_range.mp hr) p (fun he' => hf (subset_toMeasurable lineLaw _ he'))

theorem stable_visit_blocks_many {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ D : ℕ, 0 < D → ∀ b : ℝ, 0 < b → ∀ f : ℕ → ℕ,
        (∀ i < D, 0 < f i ∧ (f i:ℝ)*b ≤ 1) →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∃ I : Finset ℕ, I ⊆ range D ∧ (D:ℝ) ≤ 2*I.card ∧ ∀ i ∈ I,
            ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
              turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
                ∀ r < f i, ((visitBlocks b (f i) r x j).card:ℝ) ≤ K/√(f i*b) := by
  obtain ⟨K,hK,h⟩ := stable_visit_blocks hR (half_pos hq)
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with u h k hk hl hr D hD b hb f hf
  apply good_half hD
  intro i hi
  exact h k hk hl hr b hb (f i) (hf i hi).1 (hf i hi).2

end OracleCount.GridCone
