module

public import FrequencyRule.Errors

/-! # Every penalized histogram has the oracle's constant

`freq_fits`: one random variable bounds the loss of all near minimizers of the penalized
criterion, and n^{2/3} times its mean is at most the oracle's constant plus η. `low_fits` is the
same for the penalty alone. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ}

private theorem young {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) : a ≤ θ * a ^ 2 + 1/θ := by
  have h1 : 0 ≤ (θ * a - 1) ^ 2 / θ := by positivity
  have h2 : (θ * a - 1) ^ 2 / θ = θ * a ^ 2 - 2 * a + 1/θ := by field_simp; ring
  rw [h2] at h1; linarith

/-- The bound for all fits to penalty + δ · criterion with 0 ≤ δ ≤ m/(4 n^{1/3}). -/
theorem weight_fits (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (cosLevels n)}
    (hs : ∀ n, FreqSelect n (s n)) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ U n X) ∧
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ (δ : ℝ) (B : Bins), 0 ≤ δ →
        4 * δ * ratio n (2^(s n X : ℕ)) ≤ 1 →
          WeightFit X (maxBin n (2^(s n X : ℕ))) (2^(s n X : ℕ)) δ (τ n) B →
            histLoss f X B ≤ U n X := by
  have hp := sampleLaw_prob h
  obtain ⟨C, hC, hS⟩ := exists_errors h
  obtain ⟨K, hK, hW⟩ := cbrtBins_loss h
  -- The parameters t, T₀ and θ.
  set ℓ := limitRisk f
  set t := min (1/4) (η / (32 * (|ℓ| + 1)))
  have ht : 0 < t := by positivity
  have ht4 : t ≤ 1/4 := min_le_left _ _
  have htη : 8 * t * (|ℓ| + 1) ≤ η/4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1/4) (η / (32 * (|ℓ| + 1))))
      (by positivity : 0 ≤ |ℓ| + 1)
    have e : η / (32 * (|ℓ| + 1)) * (|ℓ| + 1) = η/32 := by field_simp
    rw [e] at this
    linarith
  have hη' : 0 < min (η/4) 1 := by positivity
  obtain ⟨T₀, hT₁, hT₀, Ua, a0, -, ai, al, ab⟩ := short_competitor h hη' ⌈1/t⌉₊
  have hTt : 1/t ≤ T₀ := (Nat.le_ceil _).trans (by exact_mod_cast hT₁)
  have hT1 : (1:ℝ) ≤ T₀ := by exact_mod_cast hT₀
  set A := 3 * K + (6/t + 2) * C * C + 1
  have hA : 0 < A := by positivity
  set θ := min 1 (η / (8 * A))
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθA : θ * A ≤ η/8 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (η / (8 * A))) hA.le
    have e : η / (8 * A) * A = η/8 := by field_simp
    rwa [e] at this
  -- The random variables.
  have hS' (n : ℕ) : ∃ S : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ S X) ∧ (2 ≤ n → Integrable S (sampleLaw f n) ∧
      ∫ X, S X ∂sampleLaw f n ≤ C ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ j : Fin (cosLevels n), ∃ (D : ℝ → ℝ) (V : ℝ),
        ErrBound f X (maxBin n (2^(j:ℕ))) D ∧ MemLp D 2 unitVol ∧
        ∫ x in (0:ℝ)..1, D x ^ 2 ≤ V ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
          cbrt n ^ 2 * lowErr f X (2^(j:ℕ)) (maxBin n (2^(j:ℕ))) V ≤
            C * (θ * S X + ((2^(j:ℕ) : ℕ):ℝ) / cbrt n / θ) +
              2 * (cbrt n ^ 2 * sqDist (linPilot (cosKer (2^(j:ℕ))) X) f) ∧
          cbrt n ^ 2 * ((2 * ∫ x in (0:ℝ)..1, |deriv f x| * D x) / ratio n (2^(j:ℕ))) ≤
            C * (θ * S X + ((2^(j:ℕ) : ℕ):ℝ) / cbrt n / θ)) := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun h => by omega⟩
    · obtain ⟨S, h1, h2⟩ := hS n hn; exact ⟨S, h1, fun _ => h2⟩
  choose S s0 hS2 using hS'
  obtain ⟨zi, zl⟩ := freq_small h hs
  obtain ⟨pi, pl⟩ := freq_pilot h hs
  let Z (n : ℕ) (X : Fin n → ℝ) : ℝ := ((2^(s n X : ℕ) : ℕ):ℝ) / cbrt n
  let P (n : ℕ) (X : Fin n → ℝ) : ℝ := sqDist (linPilot (cosKer (2^(s n X : ℕ))) X) f
  let W (n : ℕ) (X : Fin n → ℝ) : ℝ := histLoss f X (cbrtBins n)
  have z0 (n X) : 0 ≤ Z n X := by simp only [Z, cbrt]; positivity
  have p0 (n X) : 0 ≤ P n X := sqDist_nonneg _ _
  let M : ℝ := (3 * (T₀:ℝ)^4 + (6/t + 2) * C) / θ
  have hM : 0 ≤ M := by positivity
  let U (n : ℕ) (X : Fin n → ℝ) : ℝ := (1 + 8*t) * Ua n X + 3 * θ * cbrt n ^ 2 * W n X ^ 2 +
    M / cbrt n ^ 2 * Z n X + (6/t + 2) * C * θ / cbrt n ^ 2 * S n X + 12/t * P n X + 2 * τ n
  have hint : ∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤
        (1 + 8*t) * ((n:ℝ)^(2/3:ℝ) * ∫ X, Ua n X ∂sampleLaw f n) + θ * A +
          (M * ∫ X, Z n X ∂sampleLaw f n + 12/t * (cbrt n ^ 2 * ∫ X, P n X ∂sampleLaw f n) +
            2 * ((n:ℝ)^(2/3:ℝ) * τ n)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hT := zero_lt_one.trans_le (cbrt_ge_one (by omega : 1 ≤ n))
    obtain ⟨-, w1, w2⟩ := hW n (by omega)
    obtain ⟨s1, s2, -⟩ := hS2 n hn
    have i1 := (ai n (by omega)).const_mul (1 + 8*t)
    have i2 := w1.const_mul (3 * θ * cbrt n ^ 2)
    have i3 := (zi n).const_mul (M / cbrt n ^ 2)
    have i4 := s1.const_mul ((6/t + 2) * C * θ / cbrt n ^ 2)
    have i5 := (pi n hn).const_mul (12/t)
    refine ⟨((((i1.add i2).add i3).add i4).add i5).add (integrable_const _), ?_⟩
    have e : ∫ X, U n X ∂sampleLaw f n = (1 + 8*t) * ∫ X, Ua n X ∂sampleLaw f n +
        3 * θ * cbrt n ^ 2 * ∫ X, W n X ^ 2 ∂sampleLaw f n +
        M / cbrt n ^ 2 * ∫ X, Z n X ∂sampleLaw f n +
        (6/t + 2) * C * θ / cbrt n ^ 2 * ∫ X, S n X ∂sampleLaw f n +
        12/t * ∫ X, P n X ∂sampleLaw f n + 2 * τ n := by
      have j1 := integral_add ((((i1.add i2).add i3).add i4).add i5)
        (integrable_const (μ := sampleLaw f n) (2 * τ n))
      have j2 := integral_add (((i1.add i2).add i3).add i4) i5
      have j3 := integral_add ((i1.add i2).add i3) i4
      have j4 := integral_add (i1.add i2) i3
      have j5 := integral_add i1 i2
      simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ,
        one_smul] at j1 j2 j3 j4 j5
      simp only [U, Z, P, W]
      rw [j1, j2, j3, j4, j5]
    rw [e, cbrt_sq]
    have k1 : cbrt n ^ 2 * (3 * θ * cbrt n ^ 2 * ∫ X, W n X ^ 2 ∂sampleLaw f n) ≤ θ * (3 * K) := by
      have := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ 3 * θ * cbrt n ^ 4)
      have e1 : 3 * θ * cbrt n ^ 4 * (K / cbrt n ^ 4) = θ * (3 * K) := by field_simp
      rw [e1] at this
      refine le_trans (le_of_eq ?_) this
      simp only [W]; ring
    have k2 : cbrt n ^ 2 * ((6/t + 2) * C * θ / cbrt n ^ 2 * ∫ X, S n X ∂sampleLaw f n) ≤
        θ * ((6/t + 2) * C * C) := by
      have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ (6/t + 2) * C * θ)
      refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
      field_simp
    have k3 : cbrt n ^ 2 * (M / cbrt n ^ 2 * ∫ X, Z n X ∂sampleLaw f n) =
        M * ∫ X, Z n X ∂sampleLaw f n := by field_simp
    have k4 : θ * A = θ * (3 * K) + θ * ((6/t + 2) * C * C) + θ := by simp only [A]; ring
    rw [k4]
    linarith
  have hlim : Tendsto (fun n : ℕ => M * ∫ X, Z n X ∂sampleLaw f n +
      12/t * (cbrt n ^ 2 * ∫ X, P n X ∂sampleLaw f n) + 2 * ((n:ℝ)^(2/3:ℝ) * τ n)) atTop (𝓝 0) := by
    have h1 := ((zl.const_mul M).add (pl.const_mul (12/t))).add (hτ.const_mul 2)
    simp only [mul_zero, add_zero] at h1
    exact h1
  refine ⟨U, fun n X => ?_, hint.mono fun n hn => hn.1, ?_, ?_⟩
  · have := a0 n X; have := z0 n X; have := s0 n X; have := p0 n X; have := hτ0 n
    positivity
  · filter_upwards [hint, al, hlim.eventually (gt_mem_nhds (show 0 < η/8 by positivity))]
      with n h1 h2 h3
    have k1 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + 8*t)
    have k2 : ℓ + min (η/4) 1 ≤ |ℓ| + 1 := add_le_add (le_abs_self _) (min_le_right _ _)
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 8*t)
    have k4 := min_le_left (η/4) 1
    linarith [h1.2]
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hT := zero_lt_one.trans_le (cbrt_ge_one hn1)
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  filter_upwards [(hS2 n hn).2.2, hreg] with X hX hr δ B hδ hδr hB
  have hX01 (i) : X i ∈ Ico (0:ℝ) 1 := Ioo_subset_Ico_self (hr.mem i)
  obtain ⟨D, V, d1, d2, d3, d4⟩ := hX (s n X)
  obtain ⟨d5, d6⟩ := d4 θ hθ hθ1
  have hm := freq_pos (s n X : ℕ)
  have hmT := freq_le hn1 (s n X)
  have hm0 : (0:ℝ) < ((2^(s n X : ℕ) : ℕ):ℝ) := by exact_mod_cast hm
  have hr0 : 0 < ratio n (2^(s n X : ℕ)) := div_pos hT hm0
  have hw : 0 ≤ maxBin n (2^(s n X : ℕ)) :=
    (by positivity : (0:ℝ) ≤ 1/n).trans (inv_le_maxBin hn1 hm hmT)
  have hZr : Z n X * ratio n (2^(s n X : ℕ)) = 1 := by simp only [Z, ratio]; field_simp
  change _ ≤ C * (θ * S n X + Z n X / θ) + 2 * (cbrt n ^ 2 * P n X) at d5
  change _ ≤ C * (θ * S n X + Z n X / θ) at d6
  set r := ratio n (2^(s n X : ℕ))
  set q := 2 * ∫ x in (0:ℝ)..1, |deriv f x| * D x with hq
  set R := lowErr f X (2^(s n X : ℕ)) (maxBin n (2^(s n X : ℕ))) V
  set E := C * (θ * S n X + Z n X / θ)
  have hq0 : 0 ≤ q := by
    refine mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_)
    exact mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans
      (d1 x x x hx.1 le_rfl hx.2 (by simpa using hw) (by simpa using hw)))
  have tail : 6/t * R + 8 * (δ * q) + 2 * τ n ≤
      (M - 3 * (T₀:ℝ)^4 / θ) / cbrt n ^ 2 * Z n X +
        (6/t + 2) * C * θ / cbrt n ^ 2 * S n X + 12/t * P n X + 2 * τ n := by
    have t1 : R ≤ (E + 2 * (cbrt n ^ 2 * P n X)) / cbrt n ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact d5
    have t2 : 4 * (δ * q) ≤ q / r := by
      rw [le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_right hδr hq0]
    have t3 : q / r ≤ E / cbrt n ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact d6
    have t4 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 6/t)
    have e1 : 6/t * ((E + 2 * (cbrt n ^ 2 * P n X)) / cbrt n ^ 2) + 2 * (E / cbrt n ^ 2) =
        (M - 3 * (T₀:ℝ)^4 / θ) / cbrt n ^ 2 * Z n X +
        (6/t + 2) * C * θ / cbrt n ^ 2 * S n X + 12/t * P n X := by
      simp only [E, M]; field_simp; ring
    linarith
  have hUa := a0 n X
  have hzT : 0 ≤ 3 * (T₀:ℝ)^4 / θ / cbrt n ^ 2 * Z n X := by have := z0 n X; positivity
  have hsplit : (M - 3 * (T₀:ℝ)^4 / θ) / cbrt n ^ 2 * Z n X =
      M / cbrt n ^ 2 * Z n X - 3 * (T₀:ℝ)^4 / θ / cbrt n ^ 2 * Z n X := by ring
  rw [hsplit] at tail
  have hW0 : 0 ≤ W n X := histLoss_nonneg _ _ _
  change _ ≤ (1 + 8*t) * Ua n X + 3 * θ * cbrt n ^ 2 * W n X ^ 2 +
    M / cbrt n ^ 2 * Z n X + (6/t + 2) * C * θ / cbrt n ^ 2 * S n X + 12/t * P n X + 2 * τ n
  rcases le_total ((T₀:ℝ)^4) r with hc | hc
  · -- Many cells per frequency: the best histogram with short bins.
    obtain ⟨A', b1, b2⟩ := ab n hn1 X
    have hδt : δ ≤ t := by
      have h1 : (T₀:ℝ) ≤ T₀^4 := le_self_pow₀ hT1 (by norm_num)
      have h2 : δ * (1/t) ≤ δ * r := mul_le_mul_of_nonneg_left (hTt.trans (h1.trans hc)) hδ
      have h3 : δ * (1/t) ≤ 1 := by nlinarith
      rwa [mul_one_div, div_le_one ht] at h3
    have k := fit_compare h (by omega) hX01 hw d1 d2 d3 hδ hδt ht (by linarith) (hτ0 n) hB
      (b1.mono (inv_blocks_le_maxBin hn1 hT₀ hc))
    have k1 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 1 + 4*(t+t))
    have k2 : 0 ≤ 3 * θ * cbrt n ^ 2 * W n X ^ 2 := by positivity
    linarith
  · -- The other case is rare: equal bins.
    have hr1 : 1 ≤ r := (one_le_div hm0).mpr hmT
    have hδ4 : δ ≤ 1/4 := by nlinarith
    have k := fit_compare h (by omega) hX01 hw d1 d2 d3 hδ hδ4 ht (by linarith) (hτ0 n) hB
      ((cbrtBins_short hn1).mono (inv_cbrt_le_maxBin hn1 hm hmT))
    have k1 : (1 + 4*(t + 1/4)) * W n X ≤ 3 * W n X :=
      mul_le_mul_of_nonneg_right (by linarith) hW0
    have k2 := young (mul_nonneg (sq_nonneg (cbrt n)) hW0) hθ
    have k3 : 1 ≤ (T₀:ℝ)^4 * Z n X := by
      rw [← hZr, mul_comm]; exact mul_le_mul_of_nonneg_right hc (z0 n X)
    have k4 : cbrt n ^ 2 * W n X ≤ θ * (cbrt n ^ 2 * W n X) ^ 2 + (T₀:ℝ)^4 * Z n X / θ :=
      k2.trans (add_le_add_right (div_le_div_of_nonneg_right k3 hθ.le) _)
    have k5 : W n X ≤ θ * cbrt n ^ 2 * W n X ^ 2 + (T₀:ℝ)^4 / θ / cbrt n ^ 2 * Z n X := by
      refine le_of_mul_le_mul_left (k4.trans_eq ?_) (by positivity : 0 < cbrt n ^ 2)
      field_simp
    have k6 : 3 * (T₀:ℝ)^4 / θ / cbrt n ^ 2 * Z n X =
      3 * ((T₀:ℝ)^4 / θ / cbrt n ^ 2 * Z n X) := by ring
    have k7 : 0 ≤ (1 + 8*t) * Ua n X := by positivity
    change _ ≤ (1 + 4*(t + 1/4)) * W n X + _ + _ + _ at k
    linarith

/-- **Every penalized histogram.** Let s n minimize the cross-validation score of the cosine
series, m = 2^{s n}, Λ ≥ 4 n^{1/3}/m and n^{2/3} τ n → 0. For every η > 0 one random variable U n
bounds, for large n and almost every sample, the loss of all partitions that minimize the penalized
criterion up to τ n, and n^{2/3} E U n is at most the limit of the oracle risk plus η. -/
theorem freq_fits (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (cosLevels n)}
    (hs : ∀ n, FreqSelect n (s n)) {Λ : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hΛ : ∀ n X, 4 * ratio n (2^(s n X : ℕ)) ≤ Λ n X) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ U n X) ∧
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
        PenFit X (2^(s n X : ℕ)) (Λ n X) (τ n) B → histLoss f X B ≤ U n X := by
  obtain ⟨U, u0, u1, u2, u3⟩ := weight_fits h hs hτ0 hτ hη
  refine ⟨U, u0, u1, u2, ?_⟩
  filter_upwards [u3, eventually_ge_atTop 1] with n h1 hn
  filter_upwards [h1] with X hX B hB
  have hm0 : (0:ℝ) < ((2^(s n X : ℕ) : ℕ):ℝ) := by exact_mod_cast freq_pos _
  have hr : 1 ≤ ratio n (2^(s n X : ℕ)) := (one_le_div hm0).mpr (freq_le hn (s n X))
  have hl := hΛ n X
  have hL : 1 ≤ Λ n X := by linarith
  have hL0 : 0 < Λ n X := by linarith
  refine hX (1 / Λ n X) B (by positivity) ?_ ⟨hB.1, fun C hC => ?_⟩
  · rw [mul_one_div, div_mul_eq_mul_div]; exact (div_le_one hL0).mpr hl
  · have k := div_le_div_of_nonneg_right (hB.2 C hC) hL0.le
    have e (A : Bins) : penCrit X (2^(s n X : ℕ)) (Λ n X) A / Λ n X =
        highEnergy (2^(s n X : ℕ)) (histogram X A) + 1 / Λ n X * score X A := by
      rw [penCrit, score]; field_simp; ring
    rw [add_div, e, e] at k
    linarith [div_le_self (hτ0 n) hL]

/-- **The penalty alone.** The same for the histogram that is closest to its own first m
frequencies. -/
theorem low_fits (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (cosLevels n)}
    (hs : ∀ n, FreqSelect n (s n)) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ U n X) ∧
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
        LowFit X (2^(s n X : ℕ)) (τ n) B → histLoss f X B ≤ U n X := by
  obtain ⟨U, u0, u1, u2, u3⟩ := weight_fits h hs hτ0 hτ hη
  refine ⟨U, u0, u1, u2, u3.mono fun n h1 => h1.mono fun X hX B hB => ?_⟩
  exact hX 0 B le_rfl (by simp) ⟨hB.1, fun C hC => by simpa using hB.2 C hC⟩

end OracleCount.FrequencyRule
