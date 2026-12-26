module

public import CantorBins.Tools
public import TameBins.Measurable
import Mathlib.Tactic

/-!
# One distance for most samples

`uniform_close`: a property of the sample that holds, for each sample, for all densities close
enough to `g`, holds with high probability for all densities within one distance `δ` of `g`. With
`stable` it follows that these densities have one number of bins with high probability, if the best
histogram for `g` is unique with high probability (`one_number`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins
open TameBins

variable {n : ℕ} {f g : ℝ → ℝ} {δ : ℝ}

/-- `f` is a density on [0,1] within `δ` of `g`. -/
structure Around (g : ℝ → ℝ) (δ : ℝ) (f : ℝ → ℝ) : Prop where
  density : Density f
  domain : IsDomain f (Icc 0 1)
  close : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ

theorem Around.mono (h : Around g δ f) {δ' : ℝ} (hd : δ ≤ δ') : Around g δ' f :=
  ⟨h.density, h.domain, fun x hx => (h.close x hx).trans hd⟩

/-- Close densities have close probabilities of all sets, measurable or not. -/
theorem close_sets (hg : Density g) (hD : IsDomain g (Icc 0 1)) (h : Around g δ f)
    (S : Set (Fin n → ℝ)) : (samples g n).real S ≤ (samples f n).real S + n * δ := by
  have := hg.prob_samples n
  have := h.density.prob_samples n
  have h1 := close_laws n f g δ h.density hg h.domain hD h.close _
    (measurableSet_toMeasurable (samples f n) S)
  have h2 : (samples g n).real S ≤ (samples g n).real (toMeasurable (samples f n) S) :=
    measureReal_mono (subset_toMeasurable _ _)
  have h3 : (samples f n).real (toMeasurable (samples f n) S) = (samples f n).real S := by
    rw [measureReal_def, measure_toMeasurable, measureReal_def]
  rw [h3] at h1
  linarith [(abs_le.1 h1).1]

/-- **One distance for most samples.** `P f X` holds for each sample `X` in [0,1] if `f` is close
enough to `g`. Then there is one distance for all samples up to a small probability. So a set `A`
for `g` has at most the probability, for `f`, of a set `B` that contains the samples in `A` with
`P f`, up to `ε`. -/
theorem uniform_close (hg : Density g) (hD : IsDomain g (Icc 0 1))
    {P : (ℝ → ℝ) → (Fin n → ℝ) → Prop} (hP : ∀ X : Fin n → ℝ, (∀ i, X i ∈ Icc (0 : ℝ) 1) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around g δ f → P f X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around g δ f → ∀ A B : Set (Fin n → ℝ),
      NullMeasurableSet A (samples g n) → (∀ X ∈ A, (∀ i, X i ∈ Icc (0 : ℝ) 1) → P f X → X ∈ B) →
        (samples g n).real A - ε ≤ (samples f n).real B := by
  have := hg.prob_samples n
  let G : ℕ → Set (Fin n → ℝ) := fun j =>
    {X | (∀ i, X i ∈ Icc (0 : ℝ) 1) ∧ ∀ f, Around g (1 / (j + 1)) f → P f X}
  have hmono : Monotone G := fun i j hij X hX =>
    ⟨hX.1, fun f hf => hX.2 f (hf.mono (one_div_le_one_div_of_le (by positivity)
      (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
          linarith)))⟩
  have h1 : samples g n (⋃ j, G j) = 1 := by
    have h2 : ∀ᵐ X ∂samples g n, X ∈ ⋃ j, G j := by
      filter_upwards [ae_mem hg hD n] with X hX
      obtain ⟨δ, hδ, h⟩ := hP X hX
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
      exact mem_iUnion.2 ⟨j, hX, fun f hf => h f (hf.mono hj.le)⟩
    exact (measure_eq_measure_of_null_sdiff (subset_univ _)
      (measure_mono_null (fun X hX => hX.2) (ae_iff.1 h2))).trans measure_univ
  have h2 := tendsto_measure_iUnion_atTop (μ := samples g n) hmono
  rw [h1] at h2
  have h3 : Tendsto (fun j => (samples g n).real (G j)) atTop (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h2
    rwa [ENNReal.toReal_one] at this
  obtain ⟨j, hj⟩ := (h3.eventually_const_lt (show 1 - ε / 2 < 1 by linarith)).exists
  refine ⟨min (1 / (j + 1)) (ε / (2 * (n + 1))), by positivity, fun f hf A B hA hAB => ?_⟩
  have h4 : (samples g n).real A - ε / 2 ≤ (samples g n).real (G j ∩ A) := by
    have h5 := measureReal_inter_add_sdiff₀ (μ := samples g n) (s := G j) hA
    have h6 : (samples g n).real (G j \ A) ≤ (samples g n).real Aᶜ :=
      measureReal_mono fun X hX => hX.2
    rw [probReal_compl_eq_one_sub₀ hA] at h6
    linarith
  have h5 : (samples g n).real (G j ∩ A) ≤ (samples g n).real B :=
    measureReal_mono fun X hX => hAB X hX.2 hX.1.1 (hX.1.2 f (hf.mono (min_le_left _ _)))
  have h6 := close_sets hg hD hf B
  have h7 : n * min (1 / ((j : ℝ) + 1)) (ε / (2 * (n + 1))) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- **One number of bins** for `g` gives one number of bins for all close densities. -/
theorem one_number (hg : Density g) (hD : IsDomain g (Icc 0 1)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around g δ f →
      (samples g n).real {X | least g (Icc 0 1) X = greatest g (Icc 0 1) X} - ε ≤
        (samples f n).real {X | least f (Icc 0 1) X = greatest f (Icc 0 1) X} := by
  obtain ⟨δ, hδ, h⟩ := uniform_close hg hD (n := n)
    (P := fun f X => best f (Icc 0 1) X ⊆ best g (Icc 0 1) X) (fun X hX => by
      obtain ⟨δ, hδ, h⟩ := stable n g hg hD X hX
      exact ⟨δ, hδ, fun f hf => h f hf.density hf.domain hf.close⟩) hε
  refine ⟨δ, hδ, fun f hf => h f hf _ _ (nullMeasurableSet_eq_fun (aemeasurable_least hg hD n)
    (aemeasurable_greatest hg hD n)) fun X he hX hs => ?_⟩
  obtain ⟨⟨c, hc, h1⟩, ⟨d, hd, h2⟩, h3, -⟩ := counts_attained hf.density hf.domain hX
  refine le_antisymm h3 ?_
  rw [← h1, ← h2]
  have he : least g (Icc 0 1) X = greatest g (Icc 0 1) X := he
  exact (le_greatest (hs hd)).trans (he ▸ least_le (hs hc))

end CantorBins
