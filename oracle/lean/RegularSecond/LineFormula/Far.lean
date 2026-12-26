module

public import RegularSecond.LineGap.Localize
public import RegularSecond.LineFormula.LowMean

/-! # Localization with a rate

Outside an event of probability O(1/n) no grid far from m₀ beats the least risk. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineFormula
open Upper LineGap
variable {f f' : ℝ → ℝ} {F : ℝ}

/-- As `LineGap.noise_floor`, with the probability C/n that its proof gives. -/
theorem noise_floor_n (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 < F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} {X x m : ℝ}, Big X x n (Real.log n) m → K ≤ X →
      ∃ A : Set (Fin n → ℝ), sampleLaw f n A ≤ ENNReal.ofReal (K / n) ∧ MeasurableSet A ∧
        ∀ Y ∉ A, ∀ h a, 1 / x ^ 40 ≤ h → h ≤ 1 / x → (1 - δ) / (n * h) ≤ noise f h a Y := by
  have hs : Summable (pm f) := summable_wide hf.integrable
  have hpm := pm_nonneg_weak hf
  obtain ⟨I, hI⟩ := (hs.hasSum.eventually (lt_mem_nhds (sub_lt_self (∑' i, pm f i)
    (half_pos hδ)))).exists
  obtain ⟨C, hC, hb⟩ := block_weak hf hF
  set S := ∑ i ∈ I, pm f i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hpm i
  obtain ⟨R, hR⟩ := (I.image fun i : ℤ => |(i:ℝ)| + 1).bddAbove
  set R' := max R 0
  have hR' (i) (hi : i ∈ I) : (0:ℝ) - R' ≤ i ∧ (i:ℝ) + 1 ≤ 0 + R' := by
    have h1 : |(i:ℝ)| + 1 ≤ R := hR (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
    have h2 : R ≤ R' := le_max_left _ _
    constructor <;> linarith [neg_abs_le (i:ℝ), le_abs_self (i:ℝ)]
  set K0 := 6 * F * S + 2 * S + 1
  have hK0 : 0 < K0 := by positivity
  refine ⟨max C (max R' (max F (max (16 * C ^ 2 * K0 / δ ^ 2) (16 * F / δ)))),
    hC.trans (le_max_left _ _), fun {n X x m} hbig hX => ?_⟩
  simp only [max_le_iff] at hX
  obtain ⟨X1, X2, X3, X4, X5⟩ := hX
  have hx := hbig.x0
  have hx1 := hbig.x1
  have hn := hbig.n0
  have hn1 : 0 < n := by exact_mod_cast hn
  have hXx := hbig.large
  have hxn : x ≤ n := by rw [hbig.pow]; exact le_self_pow₀ hx1 (by norm_num)
  have hexp : exp (Real.log n) = n := exp_log hn
  have hl := hbig.l0
  obtain ⟨A, hAm, hA, hAb⟩ := hb (n := n) (I := I) (c := 0) (R := R') (s := Real.log n) (Φ := F) hn1
    hbig.log1 hexp.ge (le_max_right _ _) (by rw [hexp]; linarith) (by rw [hexp]; linarith)
    hR' (fun i _ => peak_le hF i) hF0.le
  have hprob := hf.isProbability_sample n
  refine ⟨A, ?_, hAm, fun Y hY h a h1 h2 => ?_⟩
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (hA.trans ?_)
    rw [exp_neg, hexp, ← div_eq_mul_inv]
    have : C ≤ max C (max R' (max F (max (16 * C ^ 2 * K0 / δ ^ 2) (16 * F / δ)))) := le_max_left _ _
    exact div_le_div_of_nonneg_right this hn.le
  · have hh : 0 < h := lt_of_lt_of_le (by positivity) h1
    have hhn : 1 / (n:ℝ) ≤ h := by
      refine le_trans ?_ h1
      rw [hbig.pow]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
    have hx' : 1 / x ≤ 1 := by rw [div_le_one hx]; exact hx1
    have h3 := hAb Y hY h a hhn (h2.trans hx')
    have h4 := noise_low (I := I) (δ := δ / 2) (a := a) hf (by linarith) hs hn1 hh (h2.trans hx') Y
    -- the spread
    have hsp : spread f n I h ≤ n ^ 2 * (K0 / x) := by
      have e1 : ∑ i ∈ I, peak f i * pm f i ≤ F * S := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (peak_le hF i) (hpm i)
      have e0 : 0 ≤ ∑ i ∈ I, peak f i * pm f i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (peak_nonneg_weak hf i) (hpm i)
      have e2 : (n:ℝ) ≤ n ^ 2 * (1 / x) := by
        rw [mul_one_div, le_div_iff₀ hx, pow_two]; gcongr
      have e3 : (1:ℝ) ≤ n ^ 2 * (1 / x) := (show (1:ℝ) ≤ n by exact_mod_cast hn1).trans e2
      calc _ ≤ 6 * n ^ 2 * (1 / x) * (F * S) + 2 * (n ^ 2 * (1 / x)) * S + n ^ 2 * (1 / x) := by
            unfold spread; gcongr
        _ = _ := by simp only [K0]; ring
    have h5 : C * √(Real.log n * spread f n I h) ≤ δ / 4 * n := by
      have e : √(Real.log n * spread f n I h) ≤ δ * n / (4 * C) := by
        refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have e1 := hbig.Kl X4
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at e1
        calc _ ≤ Real.log n * (n ^ 2 * (K0 / x)) := by gcongr
          _ = (16 * C ^ 2 * K0 * Real.log n) * (n ^ 2 / (16 * C ^ 2 * x)) := by field_simp
          _ ≤ (x * δ ^ 2) * (n ^ 2 / (16 * C ^ 2 * x)) := by gcongr
          _ = _ := by field_simp; norm_num
      calc _ ≤ C * (δ * n / (4 * C)) := by gcongr
        _ = _ := by field_simp
    have h6 : 4 * h * F ≤ δ / 4 := by
      rw [div_le_iff₀ hδ] at X5
      have : h * x ≤ 1 := by rwa [le_div_iff₀ hx] at h2
      have : 16 * F ≤ x * δ := X5.trans (by gcongr)
      have h7 : h * (16 * F) ≤ h * (x * δ) := by gcongr
      nlinarith
    have h7 : shortfall f h a Y (region I) ≤ δ / 2 * (n * h) := by
      calc _ ≤ h * (C * √(Real.log n * spread f n I h)) + n * h * (4 * h * F) :=
            h3.trans (le_of_eq (by ring))
        _ ≤ h * (δ / 4 * n) + n * h * (δ / 4) := by gcongr
        _ = _ := by ring
    have h8 : shortfall f h a Y (region I) / (n * h) ^ 2 ≤ δ / 2 / (n * h) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ δ / 2 * (n * h) * (n * h) := by gcongr
        _ = _ := by ring
    have h9 : (1 - δ) / (n * h) = 1 / (n * h) - (δ / 2 / (n * h) + δ / 2 / (n * h)) := by ring
    rw [h9]; linarith

end LineFormula

namespace LineH1
open LineFormula Upper LineGap
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
  {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
include hΩ hf h𝒢

/-- **Uniform margin for far grids.** -/
theorem far_margin {κ : ℝ} (hκ : 0 < κ) : ∃ ρ > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ G ∈ 𝒢, κ * lineCount f' n < |1 / G.1 - lineCount f' n| ∧
      loss f G.1 G.2 X < (3 / 2 + ρ) * (lineCount f' n / n)} ≤ ENNReal.ofReal (K / n) := by
  have hw := weak hΩ hf
  obtain ⟨c', hc', hgap⟩ := bias_gap hΩ hf hκ
  obtain ⟨c₀, hc₀, hbl⟩ := bias_lower hΩ hf
  set ρ := min c' (1 / 4)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ c' := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 4 := min_le_right _ _
  set δ := min (1 / 3) c'
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 3 := min_le_left _ _
  have hδ2 : δ ≤ c' := min_le_right _ _
  obtain ⟨K, hK, hfl⟩ := noise_floor_n hw (le_bound hΩ hf) (by positivity) hδ0
  refine ⟨ρ, hρ0, K, by linarith, ?_⟩
  filter_upwards [big_ev hΩ hf (le_max_left 1 (max K (max 6 (3 / c₀)))), hgap] with n ⟨x, hb⟩ hgn
  have hbX := hb.large
  set X₀ := max 1 (max K (max 6 (3 / c₀)))
  obtain ⟨_, X1, X4, X5⟩ : 1 ≤ X₀ ∧ K ≤ X₀ ∧ 6 ≤ X₀ ∧ 3 / c₀ ≤ X₀ := by
    have := le_refl X₀
    simpa only [X₀, max_le_iff] using this
  have hx := hb.x0
  have hx1 := hb.x1
  have hn' := hb.n0
  have hn : 0 < n := by exact_mod_cast hn'
  have m0 := hb.m0
  have hxm := hb.m1
  have hmx := hb.high
  set m := lineCount f' n with hm
  obtain ⟨A, hA, hAm, hAl⟩ := hfl hb X1
  have x40 (t : ℝ) (ht : 0 < t) (h1 : t ≤ 6 * x ^ 34) : 1 / x ^ 40 ≤ 1 / t := by
    refine one_div_le_one_div_of_le ht (h1.trans ?_)
    exact (hb.pw X4 (b := 35) (by norm_num)).trans (pow_le_pow_right₀ hx1 (by norm_num))
  have hmn : 0 < m / n := by positivity
  refine (measure_mono ?_).trans hA
  rintro Y ⟨⟨h, a⟩, hG, hfar, hY⟩
  by_contra hYA
  simp only at hfar hY
  have hfit := fits_of_mem h𝒢 hG
  have hh : 0 < h := hfit.1
  have hloss : loss f h a Y < (3 / 2 + ρ) * (m / n) := hY
  rw [loss_eq hh hw.sq] at hloss
  have hb0 := bias_nonneg f h a
  have hn0 := noise_nonneg f h a Y
  have hρm : ρ * (m / n) ≤ 1 / 4 * (m / n) := by gcongr
  rcases le_or_gt h (1 / (3 * m)) with h1 | h1
  · set H := 1 / (3 * m)
    have hH : 0 < H := by positivity
    set r := ⌊H / h⌋₊
    have hr1 : 1 ≤ H / h := by rwa [le_div_iff₀ hh, one_mul]
    have hr : 0 < r := Nat.floor_pos.2 hr1
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have r1 : r * h ≤ H := by rw [← le_div_iff₀ hh]; exact Nat.floor_le (by positivity)
    have r2 : H < (r + 1) * h := by rw [← div_lt_iff₀ hh]; exact Nat.lt_floor_add_one _
    have r3 : 1 / (6 * m) ≤ r * h := by
      have e : 1 / (6 * m) = H / 2 := by simp only [H]; field_simp; norm_num
      rw [e]; nlinarith
    have h2 := hAl Y hYA (r * h) a ((x40 (6 * m) (by positivity) (by gcongr)).trans r3)
      (r1.trans (one_div_le_one_div_of_le hx (by linarith)))
    have h3 := noise_merge_weak (a := a) hw hh hn hr Y
    have h4 : 2 * (m / n) ≤ (1 - δ) / (n * (r * h)) := by
      have hrh : 0 < r * h := by positivity
      calc 2 * (m / n) = (2 / 3) / (n * H) := by simp only [H]; field_simp
        _ ≤ (1 - δ) / (n * (r * h)) := by
            have : (2:ℝ) / 3 ≤ 1 - δ := by linarith
            gcongr
    linarith
  · rcases le_or_gt h (1 / x) with h2 | h2
    · have h3 := hAl Y hYA h a ((x40 (3 * m) (by positivity) (by linarith)).trans h1.le) h2
      have h4 := hgn h a hfit hfar
      have h5 := risk_le_weak (a := a) hw hh hn
      have h6 : (1 - δ) / (n * h) = 1 / (n * h) - δ * (1 / h / n) := by field_simp
      have h7 : c' * ((1 / h + m) / n) = c' * (1 / h / n) + c' * (m / n) := by ring
      have h8 : 0 < 1 / h / n := by positivity
      have h9 : δ * (1 / h / n) ≤ c' * (1 / h / n) := by gcongr
      have h10 : ρ * (m / n) ≤ c' * (m / n) := by gcongr
      linarith
    · have h3 := hbl h a hfit
      have h4 : 1 / x ≤ min h 1 := le_min h2.le (by rw [div_le_one hx]; exact hx1)
      have h5 : c₀ * (1 / x) ^ 2 ≤ c₀ * min h 1 ^ 2 := by gcongr
      have h6 : 3 * (m / n) ≤ c₀ * (1 / x) ^ 2 := by
        rw [div_le_iff₀ hc₀] at X5
        have h7 : 3 ≤ x * c₀ := X5.trans (by gcongr)
        calc 3 * (m / n) ≤ x * c₀ * (x ^ 34 / x ^ 100) := by rw [hb.pow]; gcongr
          _ = c₀ * (1 / x) ^ 2 * (1 / x ^ 63) := by field_simp
          _ ≤ c₀ * (1 / x) ^ 2 * 1 := by
              gcongr
              rw [div_le_one (by positivity)]
              exact one_le_pow₀ hx1
          _ = _ := mul_one _
      linarith

/-- **Far grids do not beat the least risk.** -/
theorem far_loss {κ : ℝ} (hκ : 0 < κ) : ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ G ∈ 𝒢, κ * lineCount f' n < |1 / G.1 - lineCount f' n| ∧
      loss f G.1 G.2 X < bestRisk 𝒢 f n} ≤ ENNReal.ofReal (K / n) := by
  obtain ⟨ρ,hρ,K,hK,h⟩ := far_margin hΩ hf h𝒢 hκ
  refine ⟨K,hK,?_⟩
  filter_upwards [h,best_upper hΩ hf h𝒢 hρ] with n hn hu
  rw [← add_mul] at hu
  refine (measure_mono ?_).trans hn
  rintro X ⟨G,hG,hd,hl⟩
  exact ⟨G,hG,hd,hl.trans_le hu⟩

end LineH1
end OracleCount.RegularSecond
