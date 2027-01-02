module

public import RegularSecond.LineFormula.Sample
public import RegularSecond.LineFormula.LowerRate

/-! # Polynomial failure probability for the lower bound for a finite list of grids on the sample -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineH1
open Noise LineFormula Upper Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
private theorem absorb {a b : ℝ} (hab : b < a) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D * (n:ℝ) ^ (-a) ≤ (n:ℝ) ^ (-b) / 3 := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 * D), eventually_gt_atTop 0] with n hn hn0
  change 3 * D ≤ (n:ℝ) ^ (a - b) at hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have h := mul_le_mul_of_nonneg_right hn (show 0 ≤ (n:ℝ) ^ (-a) by positivity)
  rw [← rpow_add hn', show a - b + -a = -b by ring] at h
  linarith

include hΩ hf

/-- **The light bins do not matter** for a list that is a bit shorter than m₀. -/
theorem light_lists_rate {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) : ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset (ℝ × ℝ), (∀ G ∈ S, 0 < G.1 ∧ 1 / G.1 ≤ 2 * lineCount f' n) →
    (S.card : ℝ) ≤ lineCount f' n ^ (1 - 2 * ρ) →
    sampleLaw f n {X | ∃ G ∈ S, ε * lineScale f f' n ≤
      |rest f G.1 G.2 (heavyF f n (lineCount f' n ^ (1 + ρ)) G.1 G.2) X|} ≤ ENNReal.ofReal ((n:ℝ)^(-α)) := by
  have hw := weak hΩ hf
  have hQ := sq_pos hf
  obtain ⟨C, hC, hcube⟩ := cube_le hΩ hf
  refine ⟨ρ / 6, by positivity, ?_⟩
  have hpow := absorb (show ρ / 6 < ρ / 3 by linarith)
    (48 * C / ((∫ x, f x ^ 2) * ε ^ 2) * C ^ (-(ρ / 3)))
  filter_upwards [hpow, scale_facts hΩ hf 1] with n h1 ⟨hn, hb1, _, hl, hγ⟩ S hS hcard
  have hp : IsProbabilityMeasure (sampleLaw f n) := hw.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 := hcube n
  set b := lineCount f' n
  set Q := ∫ x, f x ^ 2 with hQd
  have hb0 : 0 < b := by linarith
  set γ := lineScale f f' n with hγd
  have hγ2 : Q * b / n ^ 2 ≤ γ ^ 2 := by
    rw [hγd, lineScale, div_pow, mul_pow, sq_sqrt hQ.le, sq_sqrt (by positivity)]
    gcongr
    exact le_mul_of_one_le_right hb0.le hl
  have h3 : ∀ G ∈ S, sampleLaw f n {X | ε * γ ≤ |rest f G.1 G.2 (heavyF f n (b ^ (1 + ρ)) G.1 G.2) X|} ≤
      ENNReal.ofReal (48 * b ^ (1 + ρ) * b / (n * Q * ε ^ 2)) := by
    intro G hG
    obtain ⟨i1, i2⟩ := light_var (a := G.2) hw (one_le_rpow hb1.le (by linarith : 0 ≤ 1 + ρ))
      (hS G hG).1 hn
    have h4 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun X => sq_nonneg _) i1 ((ε * γ) ^ 2)
    have e : {X : Fin n → ℝ | ε * γ ≤ |rest f G.1 G.2 (heavyF f n (b ^ (1 + ρ)) G.1 G.2) X|} =
        {X | (ε * γ) ^ 2 ≤ rest f G.1 G.2 (heavyF f n (b ^ (1 + ρ)) G.1 G.2) X ^ 2} := by
      ext X
      rw [mem_ofPred_eq, mem_ofPred_eq, ← sq_abs (rest _ _ _ _ _)]
      exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).symm
    rw [← ofReal_measureReal (measure_ne_top _ _), e]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (b := 12 * b ^ (1 + ρ) * (2 * b) ^ 2 / n ^ 3 / (ε ^ 2 * (Q * b / n ^ 2))) ?_ ?_
    · rw [le_div_iff₀ (by positivity), mul_comm]
      have hG0 : 0 ≤ 1 / G.1 := by have := (hS G hG).1; positivity
      calc _ ≤ (ε * γ) ^ 2 * _ := by rw [mul_pow]; gcongr
        _ ≤ _ := h4.trans (i2.trans (by gcongr; exact (hS G hG).2))
    · refine le_of_eq ?_; field_simp; ring
  have e : {X : Fin n → ℝ | ∃ G ∈ S, ε * γ ≤ |rest f G.1 G.2 (heavyF f n (b ^ (1 + ρ)) G.1 G.2) X|} =
      ⋃ G ∈ S, {X | ε * γ ≤ |rest f G.1 G.2 (heavyF f n (b ^ (1 + ρ)) G.1 G.2) X|} := by
    ext X; simp
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h3).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn3 : (n:ℝ) = b ^ 3 / C := by rw [h2]; field_simp
  have e4 : b ^ (1 - 2 * ρ) * b ^ (1 + ρ) * b = b ^ (-ρ) * b ^ 3 := by
    rw [← rpow_add hb0, ← rpow_natCast b 3, ← rpow_add hb0, ← rpow_add_one hb0.ne']
    congr 1; push_cast; ring
  calc _ ≤ b ^ (1 - 2 * ρ) * (48 * b ^ (1 + ρ) * b / (n * Q * ε ^ 2)) := by gcongr
    _ = 48 * (b ^ (1 - 2 * ρ) * b ^ (1 + ρ) * b) / (n * Q * ε ^ 2) := by ring
    _ = 48 * C / (Q * ε ^ 2) * b ^ (-ρ) := by rw [e4, hn3]; field_simp
    _ = (48 * C / (Q * ε ^ 2) * C ^ (-(ρ / 3))) * (n:ℝ) ^ (-(ρ / 3)) := by
      rw [mul_assoc, ← mul_rpow hC.le hn'.le, ← h2, ← rpow_natCast b 3, ← rpow_mul hb0.le]
      push_cast
      rw [show (3:ℝ) * -(ρ / 3) = -ρ by ring]
    _ ≤ _ := h1.trans (div_le_self (by positivity) (by norm_num))

/-- **Lower bound for a list.** -/
theorem sample_lower_rate {ε d ρ : ℝ} (hε : 0 < ε) (hd : 0 < d) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hεd : ε ^ 2 ≤ 4 / 3 * d) : ∃ ω > (0:ℝ), ω ≤ 1 / 4 ∧ ∃ T > (0:ℝ), ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset (ℝ × ℝ), (∀ G ∈ S, Win f' n ω G.1) →
    (∀ G ∈ S, ∀ G' ∈ S, G ≠ G' → T ≤ |1 / G'.1 - 1 / G.1|) →
    lineCount f' n ^ d ≤ S.card → (S.card:ℝ) ≤ lineCount f' n ^ (1 - 2 * ρ) →
    sampleLaw f n {X | ∀ G ∈ S, risk f n G.1 G.2 - loss f G.1 G.2 X <
      (lev (lineCount f' n) S.card - ε) * lineScale f f' n} ≤ ENNReal.ofReal ((n:ℝ)^(-α)) := by
  classical
  have hw := weak hΩ hf
  obtain ⟨C, c, hC, hc, hkmt⟩ := LineFormula.couple
  obtain ⟨ω, hω, hω1, T, hT, K, hK, a, ha, hgauss⟩ := gauss_lower_rate hΩ hf (half_pos hε) hd
  obtain ⟨u, hu, hlight⟩ := light_lists_rate hΩ hf hρ (show 0 < ε / 4 by positivity)
  let b₀ := min 1 (min a u) / 2
  have hb₀ : 0 < b₀ := by unfold b₀; positivity
  have ha₀ : b₀ < a := by unfold b₀; linarith [min_le_right (1:ℝ) (min a u), min_le_left a u]
  have hu₀ : b₀ < u := by unfold b₀; linarith [min_le_right (1:ℝ) (min a u), min_le_right a u]
  have h₀ : b₀ < 1 := by unfold b₀; linarith [min_le_left (1:ℝ) (min a u)]
  refine ⟨ω, hω, hω1, T, hT, b₀, hb₀, ?_⟩
  filter_upwards [hgauss, hlight,
    heavy_stable hΩ hf hρ (show 0 < ε / 4 by positivity) (show 0 ≤ C + 1 / c by positivity),
    scale_facts hΩ hf 1, absorb h₀ C, absorb ha₀ 1, absorb hu₀ 1]
    with n h1 h2 h3 ⟨hn, hb1, _, hl, hγ⟩ h4 hA hU S hS hdist hc1 hc2
  have hp : IsProbabilityMeasure (dlaw f) := hw.isProbability
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set b := lineCount f' n with hbd
  have hb0 : 0 < b := by linarith
  set l := b ^ (1 + ρ) with hld
  have hl0 : 0 < l := by positivity
  set γ := lineScale f f' n
  obtain ⟨P, hP⟩ := exists_cut f n l (S ∪ (Finset.range K).image fun k => refG f' T n k) (by
    intro G hG
    rcases Finset.mem_union.mp hG with hG | hG
    · exact (hS G hG).1
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hG
      simp only [refG]; rw [← hbd]; positivity)
  have cS : ∀ G ∈ S, Cut f n l P G := fun G hG => hP G (Finset.mem_union_left _ hG)
  have cR : ∀ k < K, Cut f n l P (refG f' T n k) := fun k hk =>
    hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))
  have up (G : ℝ × ℝ) (hG : G ∈ S) : 1 / G.1 ≤ 2 * b := by
    have := (abs_le.mp (hS G hG).2).2
    have : ω * b ≤ 1 / 4 * b := by gcongr
    linarith
  have hlu : l ≤ b * √b := by
    rw [hld, rpow_add hb0, rpow_one, sqrt_eq_rpow]
    gcongr
  have hlev : ε ≤ lev b S.card := by
    refine le_sqrt_of_sq_le (hεd.trans ?_)
    have : d * log b ≤ log S.card := by
      rw [← log_rpow hb0]; exact log_le_log (by positivity) hc1
    gcongr
    rwa [le_div_iff₀ (by linarith)]
  set L := lev b S.card
  have hc3 : (S.card:ℝ) ≤ b ^ 2 := by
    refine hc2.trans ?_
    rw [← rpow_two]; exact rpow_le_rpow_of_exponent_le hb1.le (by linarith)
  let E : Set (P → ℝ) := {z | ∀ G ∈ S, -heavyS f n l P G z < (L - 3 * ε / 4) * γ}
  let F : Set (P → ℝ) := {z | ∀ G ∈ S, -heavyS f n l P G z < (L - ε / 2) * γ}
  have ms (r : ℝ) : MeasurableSet {z : P → ℝ | ∀ G ∈ S, -heavyS f n l P G z < r} := by
    have : {z : P → ℝ | ∀ G ∈ S, -heavyS f n l P G z < r} =
        ⋂ G ∈ S, {z | -heavyS f n l P G z < r} := by ext z; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun G _ =>
      measurableSet_lt (measurable_heavyS f n l P G).neg measurable_const
  have hlogn : 0 ≤ log (n:ℝ) := log_natCast_nonneg n
  have key := hkmt (dlaw f) P hn (log n / c) (by positivity) E F (ms _) (ms _) (by
    intro z hz H hH G hG
    have h5 := h3 P G (up G hG) (cS G hG) H z (fun s => by
      rw [abs_sub_comm]; exact (hH s).trans_eq (by ring))
    refine h5.trans_lt ?_
    have h6 := hz G hG
    have h7 : max (-heavyS f n l P G z) 0 < (L - 3 * ε / 4) * γ :=
      max_lt h6 (mul_pos (by linarith) hγ)
    linarith)
  have e1 : ENNReal.ofReal (C * exp (-c * (log n / c))) ≤ ENNReal.ofReal (C / n) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -c * (log n / c) = -log n by field_simp, exp_neg, exp_log hn', ← div_eq_mul_inv]
  have e2 : normalLaw (Finset P) (gcd' (dlaw f) P n ⁻¹' F) ≤ ENNReal.ofReal ((n:ℝ)^(-a)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
      (h1 l hl0 hlu P cR S (fun G hG => ⟨hS G hG, cS G hG⟩) hdist hc1 hc3))
    congr 1
    ext w
    simp only [F, mem_preimage, mem_ofPred_eq]
    exact forall₂_congr fun G hG => by rw [heavyS_gauss hw (cS G hG)]
  have hsub : {X : Fin n → ℝ | ∀ G ∈ S, risk f n G.1 G.2 - loss f G.1 G.2 X < (L - ε) * γ} ⊆
      {X | ∃ G ∈ S, ε / 4 * γ ≤ |rest f G.1 G.2 (heavyF f n l G.1 G.2) X|} ∪
        {X | ecd (dlaw f) P X ∈ E} := by
    intro X hX
    by_cases hlight : ∃ G ∈ S, ε / 4 * γ ≤ |rest f G.1 G.2 (heavyF f n l G.1 G.2) X|
    · exact .inl hlight
    refine .inr fun G hG => ?_
    push Not at hlight
    have h5 := (abs_lt.mp (hlight G hG)).2
    have h6 := split_loss hw (cS G hG) X
    have h7 := hX G hG
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (h2 S (fun G hG => ⟨(hS G hG).1, up G hG⟩) hc2)
      (key.trans (add_le_add e1 e2))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rpow_neg hn'.le, rpow_one, ← div_eq_mul_inv] at h4
  linarith

end LineH1
end OracleCount.RegularSecond
