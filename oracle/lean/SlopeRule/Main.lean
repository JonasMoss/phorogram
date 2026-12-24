module

public import SlopeRule.Basic
public import FrequencyRule.Rule

/-! # A consistent slope is enough

`slope_fits`: let the slope s n X be computed from the same sample, with squared L² error at most
E n X, where the mean of E n X tends to zero at any rate. Over the histograms with bins of length
at most β n^{-1/3}, all minimizers of the criterion have the oracle's constant, up to η, once β is
large. `slope_sharp` adds the lower bound.

`slope_sharp_grow`: if β = β n → ∞ and (β n)⁴ E(error) → 0, the limit is exact. Such β n exist for
every consistent slope (`exists_grow`). Both follow from `slope_sharp_cap`. -/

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

/-- The excess over a competitor: v bounds the noise, e the error of the slope. -/
private def excess (T β θ J v e t : ℝ) : ℝ :=
  8 * θ * T ^ 6 / β * v ^ 2 + 2 / θ / T ^ 2 * e + (t + (8 * θ * β + 16 * θ * β^4 * J) / T ^ 2)

private theorem excess_mean {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {T β θ J C t : ℝ}
    {A V E : (Fin n → ℝ) → ℝ} (hT : 0 < T) (hβ : 0 < β) (hθ : 0 < θ) (hA : Integrable A μ)
    (hV : Integrable (fun X => V X ^ 2) μ) (hE : Integrable E μ)
    (hm : ∫ X, V X ^ 2 ∂μ ≤ C * (β / T / T ^ 3) ^ 2) :
    Integrable (fun X => A X + excess T β θ J (V X) (E X) t) μ ∧
      T ^ 2 * ∫ X, (A X + excess T β θ J (V X) (E X) t) ∂μ ≤ T ^ 2 * ∫ X, A X ∂μ +
        (8 * θ * (C * β) + (8 * θ * β + 16 * θ * β^4 * J)) + (2 / θ * ∫ X, E X ∂μ + T ^ 2 * t) := by
  have i2 := hV.const_mul (8 * θ * T ^ 6 / β)
  have i3 := hE.const_mul (2 / θ / T ^ 2)
  have i4 := integrable_const (μ := μ) (t + (8 * θ * β + 16 * θ * β^4 * J) / T ^ 2)
  refine ⟨hA.add ((i2.add i3).add i4), ?_⟩
  have j1 := integral_add hA ((i2.add i3).add i4)
  have j2 := integral_add (i2.add i3) i4
  have j3 := integral_add i2 i3
  simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ,
    one_smul] at j1 j2 j3
  simp only [excess]
  rw [j1, j2, j3]
  have k1 : T ^ 2 * (8 * θ * T ^ 6 / β * ∫ X, V X ^ 2 ∂μ) ≤ 8 * θ * (C * β) := by
    have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8 * θ * T ^ 8 / β)
    refine (le_of_eq (by ring)).trans (this.trans_eq ?_)
    field_simp
  have k2 : T ^ 2 * (2 / θ / T ^ 2 * ∫ X, E X ∂μ + (8 * θ * β + 16 * θ * β^4 * J) / T ^ 2) =
      2 / θ * ∫ X, E X ∂μ + (8 * θ * β + 16 * θ * β^4 * J) := by field_simp
  linarith

private theorem excess_bound {T β θ J v e t d q : ℝ} (hT : 0 < T) (hβ : 0 < β) (hθ : 0 < θ)
    (hJ : 0 ≤ J) (hv : 0 ≤ v) (hd : d ≤ v) (hq : q ≤ e) (he : 0 ≤ e) :
    t + 4 * (√(8 * d + 8 * (β / T) ^ 4 * J) * √q) ≤ excess T β θ J v e t := by
  have k1 : √(8 * d + 8 * (β / T) ^ 4 * J) ≤ √(8 * v + 8 * (β / T) ^ 4 * J) :=
    Real.sqrt_le_sqrt (by linarith)
  have k2 := mul_le_mul k1 (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have k3 := young4 (a := 8 * v + 8 * (β / T) ^ 4 * J) (b := e) (by positivity) he
    (show 0 < θ * T ^ 2 by positivity)
  -- v ≤ (v² T⁴/β + β/T⁴)/2.
  have k4 : 16 * θ * T ^ 2 * v ≤ 8 * θ * T ^ 6 / β * v ^ 2 + 8 * θ * β / T ^ 2 := by
    have h1 : 0 ≤ 8 * θ / (β * T ^ 2) * (T ^ 4 * v - β) ^ 2 := by positivity
    have h2 : 8 * θ / (β * T ^ 2) * (T ^ 4 * v - β) ^ 2 =
        8 * θ * T ^ 6 / β * v ^ 2 + 8 * θ * β / T ^ 2 - 16 * θ * T ^ 2 * v := by
      field_simp; ring
    linarith
  have k5 : 2 * (θ * T ^ 2) * (8 * v + 8 * (β / T) ^ 4 * J) + 2 / (θ * T ^ 2) * e =
      16 * θ * T ^ 2 * v + 16 * θ * β^4 * J / T ^ 2 + 2 / θ / T ^ 2 * e := by field_simp; ring
  rw [k5] at k3
  rw [excess, add_div]
  linarith

/-- A bound above 1 on the bins is no bound. -/
theorem SlopeFit.min_one {X : Fin n → ℝ} {w τ : ℝ} {s : ℝ → ℝ} {B : Bins}
    (h : SlopeFit X w s τ B) : SlopeFit X (min w 1) s τ B := by
  refine ⟨⟨h.1.1, fun e he => le_min (h.1.2 e he) ?_⟩, fun C hC =>
    h.2 C ⟨hC.1, fun e he => (hC.2 e he).trans (min_le_left _ _)⟩⟩
  have := h.1.1.proper e he; linarith

/-- One random variable U n bounds the loss of all fits, and n^{2/3} times its mean is at most the
limit of the oracle risk plus η. The bound β n on the bins may grow, if the fourth power times the
error of the slope tends to zero. -/
theorem slope_fits_cap (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℕ → ℝ, (∀ᶠ n in atTop, β₀ ≤ β n) →
      Tendsto (fun n => β n ^ 4 * ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0) →
      ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
        SlopeFit X (β n / cbrt n) (s n X) (τ n) B → histLoss f X B ≤ U n X := by
  have hp := sampleLaw_prob h
  obtain ⟨T₀, -, hT₀, Ua, -, -, ai, al, ab⟩ := short_competitor h (half_pos hη) 1
  have hT1 : (1:ℝ) ≤ T₀ := by exact_mod_cast hT₀
  obtain ⟨C, hC, hW⟩ := exists_window h
  refine ⟨T₀, by linarith, fun β hβ hl => ?_⟩
  set J := ∫ x in (0:ℝ)..1, deriv f x ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let b (n : ℕ) : ℝ := min (β n) (cbrt n)
  have ev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ (T₀:ℝ) ≤ b n ∧ 0 < cbrt n := by
    filter_upwards [eventually_ge_atTop 2, hβ, FrequencyRule.cbrt_tendsto.eventually_ge_atTop (T₀:ℝ)]
      with n h1 h2 h3
    exact ⟨h1, le_min h2 h3, by linarith⟩
  have hV (n : ℕ) : ∃ (V : (Fin n → ℝ) → ℝ) (D : (Fin n → ℝ) → ℝ → ℝ),
      2 ≤ n ∧ (T₀:ℝ) ≤ b n ∧ 0 < cbrt n → WindowBound f (b n / cbrt n) C V D := by
    by_cases hn : 2 ≤ n ∧ (T₀:ℝ) ≤ b n ∧ 0 < cbrt n
    · obtain ⟨h2, h3, hT⟩ := hn
      have hb : b n ≤ cbrt n := min_le_right _ _
      have hb1 : 1 ≤ b n := hT1.trans h3
      have h1 : 1 / (n:ℝ) ≤ b n / cbrt n := by
        rw [cbrt_cube n]
        exact div_le_div₀ (by linarith) hb1 hT (le_self_pow₀ (hb1.trans hb) (by norm_num))
      obtain ⟨V, D, hVD⟩ := hW n h2 _ h1 ((div_le_one hT).mpr hb)
      exact ⟨V, D, fun _ => hVD⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, fun h' => (hn h').elim⟩
  choose V D hVD using hV
  set A := 8 * (C + 1) + 16 * J
  have hA : 0 < A := by positivity
  set δ := η / (8 * A)
  have hδ : 0 < δ := by positivity
  have hδA : δ * A = η / 8 := by simp only [δ]; field_simp
  let θ (n : ℕ) : ℝ := δ / b n ^ 4
  let U (n : ℕ) (X : Fin n → ℝ) : ℝ :=
    Ua n X + excess (cbrt n) (b n) (θ n) J (V n X) (E n X) (τ n)
  have hint : ∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, Ua n X ∂sampleLaw f n + η / 8 +
          (2 / δ * (β n ^ 4 * ∫ X, E n X ∂sampleLaw f n) + (n:ℝ)^(2/3:ℝ) * τ n) := by
    filter_upwards [ev, hi, he] with n hn hE hEn
    have hw := hVD n hn
    obtain ⟨h2, h3, hT⟩ := hn
    have hb1 : 1 ≤ b n := hT1.trans h3
    have hb0 : 0 < b n := by linarith
    have hθ : 0 < θ n := by positivity
    have hm := hw.mean
    rw [cbrt_cube n] at hm
    obtain ⟨i, k⟩ := excess_mean (J := J) (t := τ n) hT hb0 hθ (ai n (by omega)) hw.int hE hm
    refine ⟨i, ?_⟩
    have e1 : θ n * b n ^ 4 = δ := by simp only [θ]; field_simp
    have e2 : θ n * b n ≤ δ := by
      rw [← e1]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ hb1 (by norm_num)) hθ.le
    have e3 : 8 * θ n * (C * b n) + (8 * θ n * b n + 16 * θ n * b n ^ 4 * J) ≤ η / 8 := by
      have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 8 * (C + 1))
      calc _ = 8 * (C + 1) * (θ n * b n) + 16 * (θ n * b n ^ 4) * J := by ring
        _ ≤ 8 * (C + 1) * δ + 16 * δ * J := by rw [e1]; linarith
        _ = η / 8 := by rw [← hδA]; simp only [A]; ring
    have e4 : 2 / θ n * ∫ X, E n X ∂sampleLaw f n ≤
        2 / δ * (β n ^ 4 * ∫ X, E n X ∂sampleLaw f n) := by
      have h0 : 0 ≤ ∫ X, E n X ∂sampleLaw f n :=
        integral_nonneg fun X => (sqDist_nonneg _ _).trans (hEn X)
      have h4 : b n ^ 4 ≤ β n ^ 4 := pow_le_pow_left₀ hb0.le (min_le_left _ _) 4
      calc _ = 2 / δ * (b n ^ 4 * ∫ X, E n X ∂sampleLaw f n) := by simp only [θ]; field_simp
        _ ≤ _ := by gcongr
    rw [cbrt_sq]
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 / δ * (β n ^ 4 * ∫ X, E n X ∂sampleLaw f n) +
      (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) := by
    simpa using (hl.const_mul (2 / δ)).add hτ
  refine ⟨U, hint.mono fun n hn => hn.1, ?_, ?_⟩
  · filter_upwards [hint, al, hlim.eventually (gt_mem_nhds (show 0 < η/8 by positivity))]
      with n h1 h2 h3
    linarith [h1.2]
  filter_upwards [ev, he] with n hn hEn
  have hw := hVD n hn
  obtain ⟨h2, h3, hT⟩ := hn
  have hb0 : 0 < b n := by linarith
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  filter_upwards [hw.near, hreg] with X hX hr B hB
  have hX01 (i) : X i ∈ Ico (0:ℝ) 1 := Ioo_subset_Ico_self (hr.mem i)
  have hB' : SlopeFit X (b n / cbrt n) (s n X) (τ n) B := by
    have e : b n / cbrt n = min (β n / cbrt n) 1 := by
      simp only [b]; rw [← min_div_div_right hT.le, div_self hT.ne']
    rw [e]; exact hB.min_one
  obtain ⟨P, b1, b2⟩ := ab n (by omega) X
  have hP : Short (b n / cbrt n) P := b1.mono (by
    have h0 : 0 < cbrt n / T₀ := by positivity
    calc 1 / (blocks T₀ n : ℝ) ≤ 1 / (cbrt n / T₀) :=
          one_div_le_one_div_of_le h0 (Nat.le_ceil _)
      _ = T₀ / cbrt n := by rw [one_div_div]
      _ ≤ b n / cbrt n := by gcongr)
  have k := slope_compare h (by omega) hX01 (hs n X) hX (hw.memLp X) (by positivity) hB' hP
  have k' := excess_bound (t := τ n) (θ := θ n) hT hb0 (by positivity) hJ (hw.V_nonneg X)
    (hw.sq_le X) (hEn X) ((sqDist_nonneg _ _).trans (hEn X))
  simp only [U]
  linarith

/-- The case of a fixed β. -/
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
  obtain ⟨β₀, h0, H⟩ := slope_fits_cap h hs he hi hτ hη
  exact ⟨β₀, h0, fun β hβ => H (fun _ => β) (Eventually.of_forall fun _ => hβ)
    (by simpa using hl.const_mul (β ^ 4))⟩

/-- Slopes from the same sample, with any bounds β n on the bins that are large and do not grow too
fast. Fixed and growing bounds are special cases. -/
theorem slope_sharp_cap (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℕ → ℝ, (∀ᶠ n in atTop, β₀ ≤ β n) →
      Tendsto (fun n => β n ^ 4 * ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0) → ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n, Measurable fun X => histLoss f X (B n X)) →
      (∀ᶠ n in atTop, ∀ X, SlopeFit X (β n / cbrt n) (s n X) (τ n) (B n X)) →
      ∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n - limitRisk f| ≤ η := by
  obtain ⟨β₀, h0, H⟩ := slope_fits_cap h hs he hi hτ hη
  refine ⟨β₀, h0, fun β hβ hl B hm hB => ?_⟩
  obtain ⟨U, u1, u2, u3⟩ := H β hβ hl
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
  obtain ⟨β₀, h0, H⟩ := slope_sharp_cap h hs he hi hτ hη
  exact ⟨β₀, h0, fun β hβ => H (fun _ => β) (Eventually.of_forall fun _ => hβ)
    (by simpa using hl.const_mul (β ^ 4))⟩

/-- **A growing cap gives the exact limit.** Bins of length at most β n n^{-1/3}, where β n → ∞ and
(β n)⁴ times the mean squared error of the slope tends to zero. -/
theorem slope_sharp_grow (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun n => β n ^ 4 * ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ X, SlopeFit X (β n / cbrt n) (s n X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (limitRisk f)) := by
  have key {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n - limitRisk f| ≤ η := by
    obtain ⟨β₀, -, H⟩ := slope_sharp_cap h hs he hi hτ hη
    exact H β (hβ.eventually_ge_atTop β₀) hl B hm hB
  refine ⟨(key one_pos).mono fun n hn => hn.1, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (key (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hN n hn).2.trans_lt (half_lt_self hε)

/-- Every null sequence leaves room for a growing cap. -/
theorem exists_grow {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0)) (h0 : ∀ᶠ n in atTop, 0 ≤ m n) :
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧ Tendsto (fun n => β n ^ 4 * m n) atTop (𝓝 0) := by
  let u (n : ℕ) : ℝ := |m n| + 1 / ((n:ℝ) + 1)
  have hu0 (n : ℕ) : 0 < u n := by positivity
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using hm.abs.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨fun n => u n ^ (-(1/8):ℝ), ?_, ?_⟩
  · exact (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hu0⟩)
  · have h1 : Tendsto (fun n => √(u n)) atTop (𝓝 0) := by
      simpa using hu.sqrt
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [h0] with n hn
      have := hu0 n; positivity
    · filter_upwards [h0] with n hn
      have e : (u n ^ (-(1/8):ℝ)) ^ 4 * u n = √(u n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hu0 n).le, Real.sqrt_eq_rpow]
        nth_rewrite 2 [← Real.rpow_one (u n)]
        rw [← Real.rpow_add (hu0 n)]; norm_num
      rw [← e]
      refine mul_le_mul_of_nonneg_left ?_ (by have := hu0 n; positivity)
      have : 0 < 1 / ((n:ℝ) + 1) := by positivity
      simp only [u]; linarith [le_abs_self (m n)]

end OracleCount.SlopeRule
