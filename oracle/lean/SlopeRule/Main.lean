module

public import SlopeRule.Basic
public import FrequencyRule.Rule

/-! # A consistent slope is enough

`slope_fits`: let the slope s n X be computed from the same sample, with squared L² error at most
E n X, where the mean of E n X tends to zero at any rate. Over the histograms with bins of length at most β n^{-1/3}, all
minimizers of the criterion have the oracle's constant, up to η, once β is large.
`slope_sharp` adds the lower bound. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f : ℝ → ℝ} {n : ℕ}

private theorem young4 {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 < θ) :
    4 * (√a * √b) ≤ 2 * θ * a + 2 / θ * b := by
  have h1 : 0 ≤ 2 / θ * (θ * √a - √b) ^ 2 := by positivity
  have h2 : 2 / θ * (θ * √a - √b) ^ 2 = 2 * θ * √a ^ 2 - 4 * (√a * √b) + 2 / θ * √b ^ 2 := by
    field_simp; ring
  rw [h2, Real.sq_sqrt ha, Real.sq_sqrt hb] at h1
  linarith

/-- One random variable U n bounds the loss of all fits, and n^{2/3} times its mean is at most the
limit of the oracle risk plus η. -/
theorem slope_fits (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    (hl : Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
        SlopeFit X (β / cbrt n) (s n X) (τ n) B → histLoss f X B ≤ U n X := by
  have hp := sampleLaw_prob h
  obtain ⟨T₀, -, hT₀, Ua, -, -, ai, al, ab⟩ := short_competitor h (half_pos hη) 1
  have hT1 : (1:ℝ) ≤ T₀ := by exact_mod_cast hT₀
  obtain ⟨C, hC, hW⟩ := exists_window h
  refine ⟨T₀, by linarith, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := hT1.trans hβ
  have hβ0 : 0 < β := by linarith
  set J := ∫ x in (0:ℝ)..1, deriv f x ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  -- For large n the bound on the bins is a proper window.
  have ev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ β ≤ cbrt n := by
    have : Tendsto cbrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
    exact (eventually_ge_atTop 2).and (this.eventually_ge_atTop β)
  have hV (n : ℕ) : ∃ (V : (Fin n → ℝ) → ℝ) (D : (Fin n → ℝ) → ℝ → ℝ),
      2 ≤ n ∧ β ≤ cbrt n → WindowBound f (β / cbrt n) C V D := by
    by_cases hn : 2 ≤ n ∧ β ≤ cbrt n
    · have hT : 0 < cbrt n := hβ0.trans_le hn.2
      have h1 : 1 / (n:ℝ) ≤ β / cbrt n := by
        rw [cbrt_cube n]
        exact div_le_div₀ hβ0.le hβ1 hT (le_self_pow₀ (hβ1.trans hn.2) (by norm_num))
      obtain ⟨V, D, hVD⟩ := hW n hn.1 _ h1 ((div_le_one hT).mpr hn.2)
      exact ⟨V, D, fun _ => hVD⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, fun h' => (hn h').elim⟩
  choose V D hVD using hV
  set A := 8 * ((C + 1) * β) + 16 * β^4 * J + 1
  have hA : 0 < A := by positivity
  set θ := η / (8 * A)
  have hθ : 0 < θ := by positivity
  have hθA : θ * A = η / 8 := by simp only [θ]; field_simp
  -- V ≤ (V² n/w + w/n)/2 with w/n = β/T⁴.
  let U (n : ℕ) (X : Fin n → ℝ) : ℝ := Ua n X +
    (8 * θ * cbrt n ^ 6 / β * V n X ^ 2 + 2 / θ / cbrt n ^ 2 * E n X +
      (τ n + (8 * θ * β + 16 * θ * β^4 * J) / cbrt n ^ 2))
  have hint : ∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, Ua n X ∂sampleLaw f n + θ * A +
          (2 / θ * ∫ X, E n X ∂sampleLaw f n + (n:ℝ)^(2/3:ℝ) * τ n) := by
    filter_upwards [ev, hi] with n hn hE
    have hT : 0 < cbrt n := hβ0.trans_le hn.2
    have hw := hVD n hn
    have i1 := ai n (by omega)
    have i2 := hw.int.const_mul (8 * θ * cbrt n ^ 6 / β)
    have i3 := hE.const_mul (2 / θ / cbrt n ^ 2)
    have i4 := integrable_const (μ := sampleLaw f n)
      (τ n + (8 * θ * β + 16 * θ * β^4 * J) / cbrt n ^ 2)
    refine ⟨i1.add ((i2.add i3).add i4), ?_⟩
    have e : ∫ X, U n X ∂sampleLaw f n = ∫ X, Ua n X ∂sampleLaw f n +
        (8 * θ * cbrt n ^ 6 / β * ∫ X, V n X ^ 2 ∂sampleLaw f n +
          2 / θ / cbrt n ^ 2 * ∫ X, E n X ∂sampleLaw f n +
          (τ n + (8 * θ * β + 16 * θ * β^4 * J) / cbrt n ^ 2)) := by
      have j1 := integral_add i1 ((i2.add i3).add i4)
      have j2 := integral_add (i2.add i3) i4
      have j3 := integral_add i2 i3
      simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ,
        one_smul] at j1 j2 j3
      simp only [U]
      rw [j1, j2, j3]
    have k1 : cbrt n ^ 2 * (8 * θ * cbrt n ^ 6 / β * ∫ X, V n X ^ 2 ∂sampleLaw f n) ≤
        8 * θ * (C * β) := by
      have := mul_le_mul_of_nonneg_left hw.mean (by positivity : 0 ≤ 8 * θ * cbrt n ^ 8 / β)
      refine (le_of_eq (by ring)).trans (this.trans_eq ?_)
      rw [cbrt_cube n]; field_simp
    have k2 : cbrt n ^ 2 * (2 / θ / cbrt n ^ 2 * ∫ X, E n X ∂sampleLaw f n +
        (8 * θ * β + 16 * θ * β^4 * J) / cbrt n ^ 2) =
          2 / θ * ∫ X, E n X ∂sampleLaw f n + (8 * θ * β + 16 * θ * β^4 * J) := by field_simp
    have k3 : θ * A = 8 * θ * (C * β) + (8 * θ * β + 16 * θ * β^4 * J) + θ := by
      simp only [A]; ring
    rw [e, cbrt_sq, k3]
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 / θ * ∫ X, E n X ∂sampleLaw f n +
      (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) := by
    simpa using (hl.const_mul (2 / θ)).add hτ
  refine ⟨U, hint.mono fun n hn => hn.1, ?_, ?_⟩
  · filter_upwards [hint, al, hlim.eventually (gt_mem_nhds (show 0 < η/8 by positivity))]
      with n h1 h2 h3
    linarith [h1.2]
  filter_upwards [ev, he] with n hn hEn
  have hT : 0 < cbrt n := hβ0.trans_le hn.2
  have hw := hVD n hn
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  filter_upwards [hw.near, hreg] with X hX hr B hB
  have hX01 (i) : X i ∈ Ico (0:ℝ) 1 := Ioo_subset_Ico_self (hr.mem i)
  obtain ⟨P, b1, b2⟩ := ab n (by omega) X
  have hP : Short (β / cbrt n) P := b1.mono (by
    have h0 : 0 < cbrt n / T₀ := by positivity
    calc 1 / (blocks T₀ n : ℝ) ≤ 1 / (cbrt n / T₀) :=
          one_div_le_one_div_of_le h0 (Nat.le_ceil _)
      _ = T₀ / cbrt n := by rw [one_div_div]
      _ ≤ β / cbrt n := by gcongr)
  have k := slope_compare h (by omega) hX01 (hs n X) hX (hw.memLp X) (by positivity) hB hP
  have hV0 := hw.V_nonneg X
  have hE0 : 0 ≤ E n X := (sqDist_nonneg _ _).trans (hEn X)
  have k1 : √(8 * (∫ x in (0:ℝ)..1, D n X x ^ 2) + 8 * (β / cbrt n) ^ 4 * J) ≤
      √(8 * V n X + 8 * (β / cbrt n) ^ 4 * J) := Real.sqrt_le_sqrt (by linarith [hw.sq_le X])
  have k2 := mul_le_mul k1 (Real.sqrt_le_sqrt (hEn X)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have k3 := young4 (a := 8 * V n X + 8 * (β / cbrt n) ^ 4 * J) (b := E n X) (by positivity) hE0
    (show 0 < θ * cbrt n ^ 2 by positivity)
  -- V ≤ (V² T⁴/β + β/T⁴)/2.
  have k4 : 16 * θ * cbrt n ^ 2 * V n X ≤
      8 * θ * cbrt n ^ 6 / β * V n X ^ 2 + 8 * θ * β / cbrt n ^ 2 := by
    have h1 : 0 ≤ 8 * θ / (β * cbrt n ^ 2) * (cbrt n ^ 4 * V n X - β) ^ 2 := by positivity
    have h2 : 8 * θ / (β * cbrt n ^ 2) * (cbrt n ^ 4 * V n X - β) ^ 2 =
        8 * θ * cbrt n ^ 6 / β * V n X ^ 2 + 8 * θ * β / cbrt n ^ 2 -
          16 * θ * cbrt n ^ 2 * V n X := by field_simp; ring
    linarith
  have k5 : 2 * (θ * cbrt n ^ 2) * (8 * V n X + 8 * (β / cbrt n) ^ 4 * J) +
      2 / (θ * cbrt n ^ 2) * E n X = 16 * θ * cbrt n ^ 2 * V n X +
        16 * θ * β^4 * J / cbrt n ^ 2 + 2 / θ / cbrt n ^ 2 * E n X := by field_simp; ring
  have k6 : (8 * θ * β + 16 * θ * β^4 * J) / cbrt n ^ 2 =
      8 * θ * β / cbrt n ^ 2 + 16 * θ * β^4 * J / cbrt n ^ 2 := add_div _ _ _
  rw [k5] at k3
  simp only [U]
  rw [k6]
  linarith

/-- **A consistent slope is enough.** For every η > 0 and every large bound β, any rule that picks
a minimizer has, for large n, scaled risk within η of the limit of the oracle risk. -/
theorem slope_sharp (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    (hl : Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n, Measurable fun X => histLoss f X (B n X)) →
      (∀ᶠ n in atTop, ∀ X, SlopeFit X (β / cbrt n) (s n X) (τ n) (B n X)) →
      ∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n - limitRisk f| ≤ η := by
  obtain ⟨β₀, h0, H⟩ := slope_fits h hs he hi hl hτ hη
  refine ⟨β₀, h0, fun β hβ B hm hB => ?_⟩
  obtain ⟨U, u1, u2, u3⟩ := H β hβ
  obtain ⟨C, -, hC⟩ := oracle_risk h
  filter_upwards [u1, u2, u3, hB, oracle_lower h hη, eventually_ge_atTop 1]
    with n h1 h2 h3 h4 h5 hn
  have h6 : ∀ᵐ X ∂sampleLaw f n, histLoss f X (B n X) ≤ U n X := h3.mono fun X hX => hX _ (h4 X)
  have hint : Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) :=
    h1.mono' (hm n).aestronglyMeasurable (h6.mono fun X hX => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (histLoss_nonneg _ _ _)])
  refine ⟨hint, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left (integral_mono (hC n hn).1 hint fun X =>
      oracleLoss_le f X (h4 X).1.1) (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))
    change limitRisk f - η ≤ _ at h5
    linarith
  · have := mul_le_mul_of_nonneg_left (integral_mono_ae hint h1 h6)
      (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))
    linarith

end OracleCount.SlopeRule
