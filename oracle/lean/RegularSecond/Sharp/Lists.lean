module

public import RegularSecond.Sharp.Half
public import RegularSecond.LineFormula.Menu
public import RegularSecond.Sharp.ListRate
public import RegularSecond.Shared.Slope

/-! # Polynomial lists miss continuous hindsight in heavy tails

For any fixed degree, a union bound at a sufficiently high power of n controls
all near-optimal widths. The far widths are handled together by localization.
-/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineH1
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- Uniform over deterministic lists with cardinality at most n^d. -/
theorem list_tail {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω) (d : ℕ) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset (ℝ × ℝ), ↑S ⊆ 𝒢 → S.card ≤ n ^ d →
    (sampleLaw f n).real {X | ∃ G ∈ S, C * lineScale f f' n <
      bestRisk 𝒢 f n - loss f G.1 G.2 X} ≤ K / n := by
  obtain ⟨C, hC, K, hK, one⟩ := grid_deviation hΩ hf d
  obtain ⟨L, hL, far⟩ := far_loss hΩ hf h𝒢 (κ := 1/2) (by norm_num)
  refine ⟨C, hC, L + K, by positivity, ?_⟩
  filter_upwards [one, far, scale_facts hΩ hf 1] with n one far ⟨hn, hb, _, _, hγ⟩ S hs hc
  have hp := (weak hΩ hf).isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set b := lineCount f' n
  let B (G : ℝ × ℝ) : Set (Fin n → ℝ) := {X | |1 / G.1 - b| ≤ 1/2 * b ∧
    C * lineScale f f' n < risk f n G.1 G.2 - loss f G.1 G.2 X}
  have near (G : ℝ × ℝ) (hG : G ∈ S) :
      (sampleLaw f n).real (B G) ≤ K / (n:ℝ) ^ (d+1) := by
    by_cases h : |1 / G.1 - b| ≤ 1/2 * b
    · obtain ⟨h1,h2⟩ := abs_le.mp h
      have hh := (fits_of_mem h𝒢 (hs hG)).1
      have hi := one (1 / G.1) G.2 (by positivity) (by linarith) (by linarith)
      rw [one_div_one_div] at hi
      exact (measureReal_mono (s₁ := B G) fun X hX => hX.2).trans hi
    · have : B G = ∅ := eq_empty_of_forall_notMem fun X hX => h hX.1
      rw [this, measureReal_empty]; positivity
  have hu : (sampleLaw f n).real (⋃ G ∈ S, B G) ≤ K / n := by
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ near).trans ?_)
    rw [nsmul_eq_mul]
    calc (S.card:ℝ) * (K / (n:ℝ) ^ (d+1)) ≤ (n:ℝ) ^ d * (K / (n:ℝ) ^ (d+1)) := by
           gcongr; exact_mod_cast hc
      _ = K / n := by rw [pow_succ]; field_simp
  have hf' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top far).trans
    (ENNReal.toReal_ofReal (show 0 ≤ L / n by positivity)).le
  rw [add_div]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hf' hu))
  rintro X ⟨G, hG, hX⟩
  rcases lt_or_ge (1 / 2 * b) |1 / G.1 - b| with h | h
  · exact .inl ⟨G, hs hG, h, by linarith [mul_pos hC hγ]⟩
  · exact .inr (mem_biUnion hG ⟨h, by linarith [bestRisk_le f n (G := G) (hs hG)]⟩)

end LineH1

variable {f f' : ℝ → ℝ} {𝒢 : Set (ℝ × ℝ)}

/-- Even the best data-dependent choice from a deterministic polynomial list
cannot improve on the risk of the best fixed grid by more than O(γₙ + 1/n).
The choice need only yield a measurable loss. -/
theorem list_mean (hf : Density f f')
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) (d : ℕ) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset (ℝ × ℝ), ↑S ⊆ 𝒢 → S.card ≤ n ^ d →
    ∀ L : (Fin n → ℝ) → ℝ, AEMeasurable L (sampleLaw f n) →
    (∀ᵐ X ∂sampleLaw f n, ∃ G ∈ S, L X = loss f G.1 G.2 X) →
    Integrable L (sampleLaw f n) ∧
    bestRisk 𝒢 f n - (∫ X, L X ∂sampleLaw f n) ≤ C * lineScale f f' n + K / n := by
  have hl : LineH1 univ f f' :=
    ⟨by simp, hf.nonneg, hf.integrable, hf.mass, hf.sq, hf.slope, fun x _ y _ => hf.ftc x y⟩
  have hΩ : (univ : Set ℝ) ∈ lineDomains := .inl rfl
  have hg : 𝒢 ∈ lineFamilies univ := by
    rcases h𝒢 with h | h
    · exact .inl ⟨h, rfl⟩
    · exact .inr (.inl h)
  obtain ⟨C, hC, K, hK, tail⟩ := LineH1.list_tail hΩ hl hg d
  refine ⟨C, hC, K, hK, ?_⟩
  filter_upwards [tail, eventually_ge_atTop 1,
    (tendsto_natCast_rpow (show (0:ℝ) < 2/3 by norm_num)).eventually_ge_atTop
      ((∫ t, f' t ^ 2) + 1)] with n ht hn hr S hs hc L hm hL
  have hp := hf.weak.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu : bestRisk 𝒢 f n ≤ 1 := by
    refine (bestRisk_upper hf h𝒢 hn).trans ?_
    rwa [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_le_one (by positivity)]
  have hi : Integrable (fun X : Fin n → ℝ => ∑ G ∈ S, loss f G.1 G.2 X) (sampleLaw f n) := by
    refine integrable_finsetSum _ fun G hG => integrable_loss hf ?_ n
    exact (fits_of_mem hg (hs hG)).1
  have iL : Integrable L (sampleLaw f n) := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hL] with X hX
    obtain ⟨G, hG, h⟩ := hX
    rw [h, Real.norm_of_nonneg (loss_nonneg _ _ _ _)]
    exact Finset.single_le_sum (f := fun G : ℝ × ℝ => loss f G.1 G.2 X)
      (fun _ _ => loss_nonneg _ _ _ _) hG
  let A := toMeasurable (sampleLaw f n) {X | ∃ G ∈ S, C * lineScale f f' n <
    bestRisk 𝒢 f n - loss f G.1 G.2 X}
  have ma : MeasurableSet A := measurableSet_toMeasurable _ _
  have ha : (sampleLaw f n).real A ≤ K / n := by
    unfold A; rw [measureReal_def, measure_toMeasurable]
    exact ht S hs hc
  have hγ : 0 ≤ C * lineScale f f' n := by unfold lineScale; positivity
  have h := integral_mono_ae ((integrable_const (bestRisk 𝒢 f n)).sub iL)
    ((integrable_const (C * lineScale f f' n)).add ((integrable_const (1:ℝ)).indicator ma)) (by
      filter_upwards [hL] with X hX
      obtain ⟨G, hG, hx⟩ := hX
      simp only [Pi.sub_apply, Pi.add_apply, hx]
      by_cases h : X ∈ A
      · rw [indicator_of_mem h]; linarith [loss_nonneg f G.1 G.2 X]
      · rw [indicator_of_notMem h, add_zero]
        exact le_of_not_gt fun hbad => h (subset_toMeasurable _ _ ⟨G, hG, hbad⟩))
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub (integrable_const _) iL, integral_add (integrable_const _)
    ((integrable_const _).indicator ma), integral_indicator ma, setIntegral_const, smul_eq_mul, mul_one,
    integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at h
  exact ⟨iL, h.trans (add_le_add le_rfl ha)⟩

/-- At every fixed polynomial degree, the lower bound holds simultaneously
for all deterministic lists and all measurable choices of loss from a list. -/
def ListRegret (𝒢 : Set (ℝ × ℝ)) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ d : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset (ℝ × ℝ), ↑S ⊆ 𝒢 → S.card ≤ n ^ d →
    ∀ L : (Fin n → ℝ) → ℝ, AEMeasurable L (sampleLaw f n) →
    (∀ᵐ X ∂sampleLaw f n, ∃ G ∈ S, L X = loss f G.1 G.2 X) →
    Integrable (fun X => L X - bestLoss 𝒢 f X) (sampleLaw f n) ∧
      (n:ℝ) ^ (-(5/6) + c) ≤ ∫ X, L X - bestLoss 𝒢 f X ∂sampleLaw f n

theorem list_regret_of_gain (hf : Density f f')
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))))
    {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (-(5/6) + c) ≤ gain 𝒢 f n) :
    ListRegret 𝒢 f (c/2) := by
  intro d
  obtain ⟨C, _, K, _, hi⟩ := list_mean hf h𝒢 d
  filter_upwards [hi, h, list_rate (f := f) (f' := f') hc C K] with n hi hg hr S hs hcard L hm hL
  obtain ⟨il, hl⟩ := hi S hs hcard L hm hL
  have ib := integrable_bestLoss hf h𝒢 n
  refine ⟨il.sub ib, ?_⟩
  rw [integral_sub il ib]
  unfold gain at hg
  linarith

/-- **Proposition 5.** Below the 1/6 log-moment threshold one density in H^(3/2)
defeats all polynomial lists, with free or fixed origin. It vanishes on the
negative half-line, so the fixed-origin statement also applies on [0,∞). -/
theorem polynomial_lists_half (θ : ℝ) (ht : θ < 1/6) (hp : 0 < θ) :
    ∃ f f' : ℝ → ℝ, DensityHalf f f' ∧ (∀ x ≤ 0, f x = 0) ∧ LogMoment f θ ∧
      ∃ c > (0:ℝ), ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))), ListRegret 𝒢 f c := by
  obtain ⟨f, f', hf, hz, hm, c, hc, h⟩ := threshold_sharp_half θ ht hp
  exact ⟨f, f', hf, hz, hm, c/2, half_pos hc,
    fun 𝒢 h𝒢 => list_regret_of_gain hf.toDensity h𝒢 hc (h 𝒢 h𝒢).2⟩

/-- The H¹ version has threshold 1/4. -/
theorem polynomial_lists (θ : ℝ) (ht : θ < 1/4) (hp : 0 < θ) :
    ∃ f f' : ℝ → ℝ, Density f f' ∧ (∀ x ≤ 0, f x = 0) ∧ LogMoment f θ ∧
      ∃ c > (0:ℝ), ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))), ListRegret 𝒢 f c := by
  obtain ⟨f, f', hf, hz, hm, c, hc, h⟩ := threshold_sharp θ ht hp
  exact ⟨f, f', hf, hz, hm, c/2, half_pos hc,
    fun 𝒢 h𝒢 => list_regret_of_gain hf h𝒢 hc (h 𝒢 h𝒢).2⟩

end OracleCount.RegularSecond
