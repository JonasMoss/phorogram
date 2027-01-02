module
public import RegularSecond.LineFormula.Far
public import RegularSecond.LineRate.Countable

/-! # Localization for arbitrary searches containing one good grid

A single grid with inverse width near the first-order optimal count is
enough. The constants and sample-size threshold are independent of the
choice of the reference grid and the rest of the family. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {𝒢 : Set (ℝ × ℝ)}


open LineFormula

private theorem reference_risk (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ h a, OracleCount.RegularSecond.Fits Ω h a →
      |1 / h / lineCount f' n - 1| ≤ δ →
      1 / h ≤ 2 * lineCount f' n ∧
      risk f n h a ≤ (3/2 + ρ/4) * (lineCount f' n / n) := by
  let δ := min (1/2) (√(ρ/32))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1/2 := min_le_left _ _
  have hδ2 : δ^2 ≤ ρ/32 := by
    rw [← sq_sqrt (show 0 ≤ ρ/32 by positivity)]
    exact pow_le_pow_left₀ hδ.le (min_le_right _ _) _
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hf.risk_smooth hΩ (by norm_num : (0:ℝ) < 1/2)
    (show 0 < ρ/8 by positivity),eventually_ge_atTop 1] with n hs hn h a hh hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm := hf.count_pos hΩ hn
  set m := lineCount f' n
  have hd' : |1/h - m| ≤ δ*m := by
    rw [← div_le_iff₀ hm,show |1/h - m| / m = |(1/h - m)/m| by rw [abs_div,abs_of_pos hm]]
    simpa [sub_div,hm.ne'] using hd
  have hd2 : |1/h - m| ≤ m/2 := hd'.trans (by nlinarith)
  have h0 := abs_le.mp hd2
  refine ⟨by linarith,?_⟩
  have h1 := (abs_le.mp (hs h a hh (by linarith))).2
  have h2 := (smooth_near hn hm hd2).2
  have h3 : 4 * (1/h - m)^2 / (m * n) ≤ ρ/8 * (m/n) := by
    rw [← sq_abs (1/h - m)]
    calc _ ≤ 4 * (δ*m)^2 / (m*n) := by gcongr
      _ = 4 * δ^2 * (m/n) := by field_simp
      _ ≤ 4 * (ρ/32) * (m/n) := by gcongr
      _ = _ := by ring
  linarith

private theorem reference_tail (hf : WeakDensity f) {h a ρ m : ℝ} (hρ : 0 < ρ)
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hh : 0 < h) (hh2 : 1/h ≤ 2*m)
    (hr : risk f n h a ≤ (3/2 + ρ/4) * (m/n)) :
    sampleLaw f n {X | (3/2 + ρ/2) * (m/n) ≤ loss f h a X} ≤
      ENNReal.ofReal (((8 * (∫ x, f x ^ 2) + 32) / (ρ/4)^2) / m) := by
  have := hf.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh0 : 0 ≤ 1 / h := by positivity
  set Q := ∫ x, f x ^ 2
  have hQ : 0 ≤ Q := by unfold Q; positivity
  obtain ⟨i1,i2⟩ := loss_var (a := a) hf hh hn
  have h1 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun X => sq_nonneg _) i1
    ((ρ/4 * (m/n))^2)
  refine le_trans (measure_mono (t := {X | (ρ/4 * (m/n))^2 ≤
    (loss f h a X - risk f n h a)^2}) ?_) ?_
  · intro X hX
    simp only [mem_ofPred_eq] at hX ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  apply le_of_mul_le_mul_left _ (show 0 < (ρ/4 * (m/n))^2 by positivity)
  refine h1.trans (i2.trans ?_)
  calc (1 / ((n:ℝ) ^ 2 * h)) ^ 2 * (4 * n ^ 2 * (h * Q) + 8 * n)
      = 4 * Q * (1 / h) / n ^ 2 + 8 * (1 / h) * (1 / h) / n ^ 3 := by field_simp
    _ ≤ 4 * Q * (2 * m) / n ^ 2 + 8 * (2 * m) * (2 * n) / n ^ 3 := by
        gcongr; exact hh2.trans (by linarith)
    _ = _ := by field_simp; ring

/-- The probability of a competitive far-away grid is O(1/m₀), uniformly
over all grid sets containing one suitable reference grid. -/
theorem uniform_far_grids (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    {κ : ℝ} (hκ : 0 < κ) : ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ 𝒢 : Set (ℝ × ℝ), (∀ G ∈ 𝒢, OracleCount.RegularSecond.Fits Ω G.1 G.2) →
    (∃ G ∈ 𝒢, |1 / G.1 / lineCount f' n - 1| ≤ δ) →
    sampleLaw f n {X | ∃ G ∈ 𝒢, κ * lineCount f' n < |1 / G.1 - lineCount f' n| ∧
      loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + c * (lineCount f' n / n)} ≤
    ENNReal.ofReal (K / lineCount f' n) := by
  have hmax : ∃ D ∈ lineFamilies Ω,
      ∀ G : ℝ × ℝ, OracleCount.RegularSecond.Fits Ω G.1 G.2 → G ∈ D := by
    by_cases h : Ω = univ
    · exact ⟨freeGrids, .inl ⟨rfl,h⟩, fun _ hG => hG.1⟩
    · exact ⟨fixedGrids, .inr (.inl rfl), fun _ hG => ⟨hG.1,hG.2.resolve_left h⟩⟩
  obtain ⟨D,hD,hfit⟩ := hmax
  obtain ⟨ρ,hρ,K,hK,hfar⟩ := hf.far_margin hΩ hD hκ
  obtain ⟨δ,hδ,hr⟩ := reference_risk hΩ hf hρ
  let R := (8 * (∫ x, f x ^ 2) + 32) / (ρ/4)^2
  have hR : 0 < R := by unfold R; positivity
  refine ⟨ρ/4,by positivity,δ,hδ,K+R,by positivity,?_⟩
  filter_upwards [hr,hfar,big_ev hΩ hf (le_refl 1),eventually_ge_atTop 1] with
    n hrn hn ⟨x,hb⟩ hn1 𝒢 h𝒢 ⟨G,hG,hd⟩
  have hm := hb.m0
  have hmn : lineCount f' n ≤ n :=
    hb.high.trans ((pow_le_pow_right₀ hb.x1 (by norm_num : 34 ≤ 100)).trans_eq hb.pow.symm)
  obtain ⟨hh2,hrr⟩ := hrn _ _ (h𝒢 G hG) hd
  have ht := reference_tail (line_weak hΩ hf) hρ hn1 hm hmn (h𝒢 G hG).1 hh2 hrr
  have hp : (0:ℝ) < n := by exact_mod_cast hn1
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add hn ht).trans ?_))
  · rintro X ⟨H,hH,h1,h2⟩
    by_cases h : (3/2 + ρ/2) * (lineCount f' n / n) ≤ loss f G.1 G.2 X
    · exact .inr h
    refine .inl ⟨H,hfit H (h𝒢 H hH),h1,?_⟩
    linarith [bestLoss_le f X hG,show 0 < ρ * (lineCount f' n / n) by positivity]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_div K R]
    exact ENNReal.ofReal_le_ofReal
      (add_le_add (div_le_div_of_nonneg_left hK.le hm hmn) le_rfl)

end OracleCount.RegularSecond.LineGap
