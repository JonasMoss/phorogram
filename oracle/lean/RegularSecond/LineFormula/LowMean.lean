module

public import RegularSecond.LineFormula.LowMain

/-! # The lower half of the formula in mean, and integrability of the least loss -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineH1
open Noise LineFormula Upper Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
  {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
include hΩ hf h𝒢

theorem integrable_best (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n) := by
  have hw := weak hΩ hf
  rcases h𝒢 with ⟨rfl, _⟩ | rfl | rfl
  · exact integrable_bestLoss_weak hw (.inl rfl) n
  · exact integrable_bestLoss_weak hw (.inr rfl) n
  · have hc : (integerGrids).Countable := by
      refine (countable_range fun m : ℕ => ((1 / (m:ℝ), (0:ℝ)) : ℝ × ℝ)).mono ?_
      rintro G ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
    have hp : ∀ G ∈ integerGrids, 0 < G.1 := by
      rintro G ⟨m, hm, rfl⟩; positivity
    refine (integrable_loss_weak hw (h := 1) (a := 0) zero_lt_one n).mono'
      (measurable_bestLoss_weak hw hc hp n).aestronglyMeasurable (.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (bestLoss_nonneg _ _ _)]
    exact bestLoss_le f X (G := (1, 0)) ⟨1, one_pos, by norm_num⟩

/-- **The lower half in mean.** -/
theorem rep_mean {M : ℕ → Set (ℝ × ℝ)} (ha : Represents f f' 𝒢 M) : Tendsto (fun n : ℕ =>
    ∫ X, max (lineValue 𝒢 f f' n - ((bestRisk 𝒢 f n - bestLoss (M n) f X) / lineScale f f' n)) 0 ∂sampleLaw f n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  set ε := min 1 (r / 8)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ r / 8 := min_le_right _ _
  filter_upwards [rep_lower hΩ hf h𝒢 ha hε hε1, good_rep hΩ hf h𝒢 ha hε hε1, scale_facts hΩ hf 1,
    value_facts hΩ hf h𝒢 one_pos] with n h1 ⟨G, hG, _, hr, i1, hD⟩ ⟨_, _, _, _, hγ⟩ ⟨_, _, h3, h4⟩
  have := (weak hΩ hf).isProbability_sample n
  have hΦ : lineValue 𝒢 f f' n ≤ 3 := by
    have : 2 / √3 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ √3 := one_le_sqrt.mpr (by norm_num)
      linarith
    linarith
  set P := sampleLaw f n
  set γ := lineScale f f' n
  set U := bestRisk 𝒢 f n
  set Φ := lineValue 𝒢 f f' n
  let D (X : Fin n → ℝ) : ℝ := |loss f G.1 G.2 X - risk f n G.1 G.2|
  let A : Set (Fin n → ℝ) := toMeasurable P {X | ∀ G ∈ M n, U - (Φ - ε) * γ < loss f G.1 G.2 X}
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hPA : P.real A ≤ ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
    rw [measure_toMeasurable]; exact h1
  have j1 : Integrable (fun X => ε + D X / γ) P := (integrable_const _).add (i1.div_const _)
  have j2 : Integrable (A.indicator fun _ => (4:ℝ)) P := (integrable_const _).indicator hA
  have hpt (X : Fin n → ℝ) : max (Φ - ((bestRisk 𝒢 f n - bestLoss (M n) f X) / lineScale f f' n)) 0 ≤
      (ε + D X / γ) + A.indicator (fun _ => (4:ℝ)) X := by
    have a0 : 0 ≤ D X / γ := div_nonneg (abs_nonneg _) hγ.le
    have a1 : 0 ≤ A.indicator (fun _ => (4:ℝ)) X := indicator_nonneg (fun _ _ => by norm_num) X
    refine max_le ?_ (by positivity)
    change Φ - (U - bestLoss (M n) f X) / γ ≤ _
    by_cases hX : X ∈ A
    · rw [indicator_of_mem hX]
      have a2 := bestLoss_le f X hG
      have a3 : loss f G.1 G.2 X - risk f n G.1 G.2 ≤ D X := le_abs_self _
      have a4 : -(ε + D X / γ) ≤ (U - bestLoss (M n) f X) / γ := by
        rw [le_div_iff₀ hγ, neg_mul, add_mul, div_mul_cancel₀ _ hγ.ne']; linarith
      linarith
    · have : X ∉ {X | ∀ G ∈ M n, U - (Φ - ε) * γ < loss f G.1 G.2 X} := fun h =>
        hX (subset_toMeasurable _ _ h)
      simp only [mem_ofPred_eq, not_forall, not_lt] at this
      obtain ⟨H, hH, h5⟩ := this
      have a2 := bestLoss_le f X hH
      have a4 : Φ - ε ≤ (U - bestLoss (M n) f X) / γ := by rw [le_div_iff₀ hγ]; linarith
      linarith
  have h5 : ∫ X, max (Φ - ((bestRisk 𝒢 f n - bestLoss (M n) f X) / lineScale f f' n)) 0 ∂P ≤ ε + (∫ X, D X ∂P) / γ + 4 * P.real A := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) (j1.add j2)
      (.of_forall hpt)).trans (le_of_eq ?_)
    have k1 := integral_add j1 j2
    have k2 := integral_add (integrable_const (μ := P) ε) (i1.div_const γ)
    simp only [Pi.add_apply] at k1 k2 ⊢
    rw [k1, k2, integral_indicator hA, integral_div]
    simp [mul_comm, D]
  have h6 : (∫ X, D X ∂P) / γ ≤ ε := by rw [div_le_iff₀ hγ]; exact hD
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => le_max_right _ _)]
  linarith

/-- **The lower half in mean.** -/
theorem lower_mean : Tendsto (fun n : ℕ =>
    ∫ X, max (lineValue 𝒢 f f' n - lineGain 𝒢 f f' X) 0 ∂sampleLaw f n) atTop (𝓝 0) := by
  exact rep_mean hΩ hf h𝒢 (represents_self (𝒢 := 𝒢) hΩ hf)

end LineH1
end OracleCount.RegularSecond
