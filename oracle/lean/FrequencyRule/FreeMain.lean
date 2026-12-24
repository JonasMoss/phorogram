module

public import FrequencyRule.FreeMean

/-! # The risk without a bound on the bins

`free_main`: the bound on the risk of all minimizers over all partitions, for any choice of the
number of frequencies with few frequencies and a small risk of the cosine series. `free_fits`: a
fixed number of frequencies, m = ⌊n^{1/3}/β⌋. `free_cv_fits`: the cross-validated number. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ}

/-- A choice of a random variable for all large n. -/
theorem choose_bound {p : ∀ n : ℕ, ((Fin n → ℝ) → ℝ) → Prop}
    (h : ∀ᶠ n in atTop, ∃ U : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ U X) ∧ p n U) :
    ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ U n X) ∧ ∀ᶠ n in atTop, p n (U n) := by
  have hex (n : ℕ) : ∃ U : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ U X) ∧
      ((∃ U : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ U X) ∧ p n U) → p n U) := by
    by_cases hn : ∃ U : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ U X) ∧ p n U
    · obtain ⟨U, h1, h2⟩ := hn; exact ⟨U, h1, fun _ => h2⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun h => (hn h).elim⟩
  choose U h1 h2 using hex
  exact ⟨U, h1, h.mono fun n hn => h2 n hn⟩

/-- The parameters: every error term is at most η/8. -/
private theorem parameters {Λ η ℓ G C : ℝ} (hΛ : 8 ≤ Λ) (hη : 0 < η) (hG : 0 ≤ G) (hC : 0 < C) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1/4 ∧ ∃ i : ℕ, ∀ T₀ : ℕ, ∃ J : ℕ, (T₀:ℝ) ≤ 2 ^ J ∧
      7000 * Λ ^ 2 * (2 ^ i) ^ 2 ≤ (2 ^ J) ^ 2 ∧ ∃ κ θ ρ ν : ℝ, 0 < κ ∧ 0 < θ ∧ 0 < ρ ∧ 0 < ν ∧
        ∀ t ≤ ν, (1 + 7 * s + 8 / Λ) * (ℓ + η/32) + 8 / Λ * (G + 2 * (2 ^ J) ^ 2 * κ + C) +
          40 * Λ ^ 2 / s * (32 * Real.pi ^ 2 * (θ * (C * (2 ^ J) ^ 2) + (1/θ + (2 ^ J) ^ 4 * G) * ρ) +
            4 * ρ + (2 * t + 400 * (2 ^ i) ^ 2 * κ) + C / 2 ^ i) ≤
              (1 + 8 / Λ) * ℓ + 8 * (G + C) / Λ + η := by
  have hΛ0 : 0 < Λ := by linarith
  have hL : 8 / Λ ≤ 1 := (div_le_one hΛ0).mpr hΛ
  set s := min (1/4) (η / (56 * (|ℓ| + 1)))
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1/4 := min_le_left _ _
  have b1 : 7 * s * ℓ ≤ η/8 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1/4) (η / (56 * (|ℓ| + 1))))
      (by positivity : 0 ≤ |ℓ| + 1)
    have e : η / (56 * (|ℓ| + 1)) * (|ℓ| + 1) = η/56 := by field_simp
    rw [e] at h1
    have h2 : s * ℓ ≤ s * (|ℓ| + 1) := by gcongr; linarith [le_abs_self ℓ]
    linarith
  have b2 : (1 + 7 * s + 8 / Λ) * (η/32) ≤ η/8 := by nlinarith
  set M := 40 * Λ ^ 2 / s
  have hM : 0 < M := by positivity
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (8 * M * C / η) (one_lt_two (α := ℝ))
  have b3 : M * (C / 2 ^ i) ≤ η/8 := by
    rw [div_lt_iff₀ hη] at hi
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨s, hs, hs1, i, fun T₀ => ?_⟩
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (max (T₀:ℝ) (84 * Λ * 2 ^ i)) (one_lt_two (α := ℝ))
  have hJ1 := (le_max_right _ _).trans hJ.le
  have hJ2 : 7000 * Λ ^ 2 * (2 ^ i) ^ 2 ≤ ((2:ℝ) ^ J) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hJ1 2
    have h2 : 0 ≤ Λ ^ 2 * (2 ^ i) ^ 2 := by positivity
    nlinarith
  have hij : ((2:ℝ) ^ i) ^ 2 ≤ (2 ^ J) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hJ1) 2
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  refine ⟨J, (le_max_left _ _).trans hJ.le, hJ2, ?_⟩
  set N : ℝ := (2 ^ J) ^ 2
  have hN : 0 < N := by positivity
  set c := 32 * Real.pi ^ 2
  have hc : 0 < c := by positivity
  set κ := η / (8 * ((2 + 400 * M) * N))
  have hκ : 0 < κ := by positivity
  have b4 : 8 / Λ * (2 * N * κ) + M * (400 * (2 ^ i) ^ 2 * κ) ≤ η/8 := by
    have h1 : 8 / Λ * (2 * N * κ) ≤ 1 * (2 * N * κ) := by gcongr
    have h2 : M * (400 * (2 ^ i) ^ 2 * κ) ≤ M * (400 * N * κ) := by gcongr
    have e : 1 * (2 * N * κ) + M * (400 * N * κ) = η/8 := by simp only [κ]; field_simp
    linarith
  set θ := η / (8 * (M * c * C * N))
  have hθ : 0 < θ := by positivity
  have b5 : M * (c * (θ * (C * N))) = η/8 := by simp only [θ]; field_simp
  set A := 1/θ + (2 ^ J) ^ 4 * G
  have hA : 0 < A := by positivity
  set ρ := η / (8 * (M * (c * A + 4)))
  have hρ : 0 < ρ := by positivity
  have b6 : M * (c * (A * ρ) + 4 * ρ) = η/8 := by simp only [ρ]; field_simp
  refine ⟨κ, θ, ρ, η / (16 * M), hκ, hθ, hρ, by positivity, fun t ht => ?_⟩
  have b7 : M * (2 * t) ≤ η/8 := by
    have h1 := mul_le_mul_of_nonneg_left ht hM.le
    have e : M * (η / (16 * M)) = η/16 := by field_simp
    linarith
  have e : 8 * (G + C) / Λ = 8 / Λ * (G + C) := by ring
  rw [e]
  linarith

/-- **The risk of all minimizers over all partitions.** The constant K depends on f only. If the
number of frequencies m is at most n^{1/3}, and in mean m/n^{1/3} and the scaled risk of the cosine
series with m frequencies are at most ρ, then n^{2/3} times the risk is at most
(1 + 8/Λ) times the limit of the oracle risk, plus K/Λ, plus η. -/
theorem free_main (h : H1Density f) : ∃ K : ℝ, 0 < K ∧ ∀ Λ : ℝ, 8 ≤ Λ → ∀ η : ℝ, 0 < η →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (m : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (τ : ℕ → ℝ),
      (∀ᶠ n in atTop, ∀ X, (m n X : ℝ) ≤ cbrt n) →
      (∀ᶠ n in atTop, MeanLE (sampleLaw f n) (fun X => (m n X : ℝ) / cbrt n) ρ) →
      (∀ᶠ n in atTop, MeanLE (sampleLaw f n)
        (fun X => cbrt n ^ 2 * sqDist (linPilot (cosKer (m n X)) X) f) ρ) →
      (∀ n, 0 ≤ τ n) → Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) →
      ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ U n X) ∧
        (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
        (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤
          (1 + 8 / Λ) * limitRisk f + K / Λ + η) ∧
        ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
          FreeFit X (m n X) Λ (τ n) B → histLoss f X B ≤ U n X := by
  obtain ⟨C, hC, hstep⟩ := free_step h
  have hG := slopeSq_nonneg f
  refine ⟨8 * (slopeSq f + C), by positivity, fun Λ hΛ η hη => ?_⟩
  obtain ⟨s, hs, hs1, i, H⟩ := parameters (ℓ := limitRisk f) hΛ hη hG hC
  obtain ⟨T₀, -, hT₀, W, w0, -, w1, w2, w3⟩ :=
    short_competitor h (by positivity : 0 < η/32) 1
  obtain ⟨J, hJ, hiJ, κ, θ, ρ, ν, hκ, hθ, hρ, hν, hsum⟩ := H T₀
  obtain ⟨a, r, hr, hflat⟩ := slope_flat (slopeF_dens h) hκ
  refine ⟨ρ, hρ, fun m τ hm hZ hP hτ0 hτ => ?_⟩
  have key : ∀ᶠ n in atTop, ∃ U : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ U X) ∧
      (Integrable U (sampleLaw f n) ∧ (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw f n ≤
          (1 + 8 / Λ) * limitRisk f + 8 * (slopeSq f + C) / Λ + η) ∧
        ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
          FreeFit X (m n X) Λ (τ n) B → histLoss f X B ≤ U X := by
    filter_upwards [hm, hZ, hP, hτ.eventually_le_const hν, w2, eventually_ge_atTop 2,
      cbrt_tendsto.eventually_ge_atTop (2 ^ J), cbrt_tendsto.eventually_gt_atTop (2 ^ J / r)]
      with n hm hZ hP hτν w2 hn hJT hrT
    have hn1 : 1 ≤ n := by omega
    have hT := zero_lt_one.trans_le (cbrt_ge_one hn1)
    have hblock : 1 / (blocks T₀ n : ℝ) ≤ 2 ^ J * (1 / cbrt n) := by
      have h0 : (0:ℝ) < T₀ := by exact_mod_cast hT₀
      calc 1 / (blocks T₀ n : ℝ) ≤ 1 / (cbrt n / T₀) :=
            one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)
        _ = T₀ * (1 / cbrt n) := by field_simp
        _ ≤ _ := by gcongr
    have hwr : 2 ^ J * (1 / cbrt n) < r := by
      rw [div_lt_iff₀ hr] at hrT
      rw [mul_one_div, div_lt_iff₀ hT]; linarith
    rw [cbrt_sq] at hτν
    have hW : MeanLE (sampleLaw f n) (fun X => cbrt n ^ 2 * W n X) (limitRisk f + η/32) := by
      refine ⟨(w1 n hn1).const_mul _, ?_⟩
      rw [integral_const_mul, ← cbrt_sq]; exact w2
    obtain ⟨U, u0, u1, u2⟩ := hstep n hn hΛ hs hs1 hκ.le hθ (hτ0 n) hiJ hJT
      (fun A hA => (hflat _ A hwr hA).2) (w0 n) hW (fun X => by
        obtain ⟨A, h1, h2⟩ := w3 n hn1 X
        exact ⟨A, h1.mono hblock, h2⟩) hm hZ hP
    have hT2 : cbrt n ^ 2 ≠ 0 := by positivity
    refine ⟨U, u0, ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hT2) _).mp u1.1, ?_⟩, u2⟩
    rw [cbrt_sq, ← integral_const_mul]
    exact u1.2.trans (hsum _ hτν)
  obtain ⟨U, u0, u1⟩ := choose_bound key
  exact ⟨U, u0, u1.mono fun n h => h.1.1, u1.mono fun n h => h.1.2, u1.mono fun n h => h.2⟩

/-! ### A fixed number of frequencies -/

/-- m = ⌊n^{1/3}/β⌋. -/
def fixedFreq (β : ℝ) (n : ℕ) : ℕ := ⌊cbrt n / β⌋₊

theorem fixedFreq_small (h : H1Density f) {ρ : ℝ} (hρ : 0 < ρ) {β : ℝ} (hβ : 1 ≤ β)
    (hβρ : 4 / ρ ≤ β) :
    (∀ n, (fixedFreq β n : ℝ) ≤ cbrt n) ∧
    (∀ᶠ n in atTop, MeanLE (sampleLaw f n) (fun _ => (fixedFreq β n : ℝ) / cbrt n) ρ) ∧
    ∀ᶠ n in atTop, MeanLE (sampleLaw f n)
      (fun X => cbrt n ^ 2 * sqDist (linPilot (cosKer (fixedFreq β n)) X) f) ρ := by
  have hp := sampleLaw_prob h
  have hβ0 : 0 < β := by linarith
  have hc0 (n : ℕ) : 0 ≤ cbrt n := by unfold cbrt; positivity
  have hle (n : ℕ) : (fixedFreq β n : ℝ) ≤ cbrt n / β :=
    Nat.floor_le (div_nonneg (hc0 n) hβ0.le)
  have hβ4 : 4 / β ≤ ρ := by
    rw [div_le_iff₀ hρ] at hβρ
    rw [div_le_iff₀ hβ0]; linarith
  have hinv : 0 < 1 / β := by positivity
  have h4 : 4 / β = 4 * (1 / β) := by ring
  refine ⟨fun n => (hle n).trans (div_le_self (hc0 n) hβ), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hT := zero_lt_one.trans_le (cbrt_ge_one hn)
    refine ⟨integrable_const _, ?_⟩
    simp only [integral_const, probReal_univ, one_smul]
    have h1 : (fixedFreq β n : ℝ) / cbrt n ≤ 1 / β := by
      rw [div_le_iff₀ hT, one_div_mul_eq_div]; exact hle n
    linarith
  have hm : Tendsto (fixedFreq β) atTop atTop :=
    tendsto_nat_floor_atTop.comp (cbrt_tendsto.atTop_div_const hβ0)
  have hb := ((bias_small h).comp hm).const_mul (4 * β ^ 2)
  rw [mul_zero] at hb
  have hsmall : 0 < 1 / (2 * β) := by positivity
  filter_upwards [eventually_ge_atTop 1, hb.eventually_lt_const hsmall,
    cbrt_tendsto.eventually_ge_atTop (2 * β)] with n hn hb hT2
  have hT := zero_lt_one.trans_le (cbrt_ge_one hn)
  obtain ⟨r1, r2⟩ := linPilot_risk_le h (goodKernel_cosKer (fixedFreq β n)) (by omega : 0 < n)
  refine ⟨r1.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left r2 (sq_nonneg _)).trans ?_
  change cbrt n ^ 2 * (sqDist (lowPart (fixedFreq β n) f) f + _) ≤ ρ
  simp only [Function.comp_apply] at hb
  have hz := sqDist_nonneg (lowPart (fixedFreq β n) f) f
  set z := sqDist (lowPart (fixedFreq β n) f) f
  have h1 : cbrt n ≤ 2 * β * (fixedFreq β n : ℝ) := by
    have h2 : cbrt n / β < fixedFreq β n + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hβ0] at h2
    linarith
  have h2 : cbrt n ^ 2 * z ≤ 4 * β ^ 2 * ((fixedFreq β n : ℝ) ^ 2 * z) := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le h1 2) hz
    linarith
  have h3 : cbrt n ^ 2 * ((1 + 2 * (fixedFreq β n : ℝ)) / n) ≤ 1 / (2 * β) + 2 * (1 / β) := by
    have e : cbrt n ^ 2 * ((1 + 2 * (fixedFreq β n : ℝ)) / n) =
        1 / cbrt n + 2 * (fixedFreq β n / cbrt n) := by
      rw [cbrt_cube n, show cbrt (n:ℕ) = cbrt n from rfl]; field_simp
    rw [e]
    have k1 : 1 / cbrt n ≤ 1 / (2 * β) := one_div_le_one_div_of_le (by positivity) hT2
    have k2 : (fixedFreq β n : ℝ) / cbrt n ≤ 1 / β := by
      rw [div_le_iff₀ hT, one_div_mul_eq_div]; exact hle n
    linarith
  have h5 : 1 / (2 * β) = 1/2 * (1 / β) := by field_simp
  rw [mul_add]
  linarith

/-- **The penalized histogram over all partitions, m = ⌊n^{1/3}/β⌋.** The constant K depends on f
only. For Λ ≥ 8 and η > 0 and all large β, one random variable U n bounds, for large n and almost
every sample, the loss of all minimizers up to τ n, and n^{2/3} E U n is at most (1 + 8/Λ) times
the limit of the oracle risk, plus K/Λ + η. -/
theorem free_bound (h : H1Density f) : ∃ K : ℝ, 0 < K ∧ ∀ Λ : ℝ, 8 ≤ Λ → ∀ η : ℝ, 0 < η →
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ τ : ℕ → ℝ, (∀ n, 0 ≤ τ n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) →
      ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ U n X) ∧
        (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
        (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤
          (1 + 8 / Λ) * limitRisk f + K / Λ + η) ∧
        ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
          FreeFit X (fixedFreq β n) Λ (τ n) B → histLoss f X B ≤ U n X := by
  obtain ⟨K, hK, H⟩ := free_main h
  refine ⟨K, hK, fun Λ hΛ η hη => ?_⟩
  obtain ⟨ρ, hρ, H⟩ := H Λ hΛ η hη
  refine ⟨max 1 (4/ρ), le_max_left _ _, fun β hβ τ hτ0 hτ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := fixedFreq_small h hρ ((le_max_left _ _).trans hβ)
    ((le_max_right _ _).trans hβ)
  exact H (fun n _ => fixedFreq β n) τ (Eventually.of_forall fun n _ => h1 n) h2 h3 hτ0 hτ

/-- For large Λ the factor and the constant do not matter. -/
theorem weight_large (f : ℝ → ℝ) {K η : ℝ} (hK : 0 < K) (hη : 0 < η) : ∃ Λ₀ : ℝ, 8 ≤ Λ₀ ∧
    ∀ Λ, Λ₀ ≤ Λ → (1 + 8 / Λ) * limitRisk f + K / Λ + η/2 ≤ limitRisk f + η := by
  have hP : 0 ≤ 2 * (8 * |limitRisk f| + K) / η := by positivity
  refine ⟨max 8 (2 * (8 * |limitRisk f| + K) / η), le_max_left _ _, fun Λ hΛ => ?_⟩
  have h8 : 0 < Λ := by linarith [(le_max_left _ _).trans hΛ]
  have h1 := (le_max_right _ _).trans hΛ
  rw [div_le_iff₀ hη] at h1
  have h2 : (8 * |limitRisk f| + K) / Λ ≤ η/2 := by rw [div_le_iff₀ h8]; linarith
  have h3 : 8 / Λ * limitRisk f ≤ 8 / Λ * |limitRisk f| := by gcongr; exact le_abs_self _
  have e : (8 * |limitRisk f| + K) / Λ = 8 / Λ * |limitRisk f| + K / Λ := by ring
  linarith

/-- **Every penalized histogram over all partitions**, with the order of the quantifiers of the
iterated limit: n → ∞, then β → ∞, then Λ → ∞. -/
theorem free_fits (h : H1Density f) {η : ℝ} (hη : 0 < η) :
    ∃ Λ₀ : ℝ, 8 ≤ Λ₀ ∧ ∀ Λ, Λ₀ ≤ Λ → ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β, β₀ ≤ β →
      ∀ τ : ℕ → ℝ, (∀ n, 0 ≤ τ n) → Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) →
      ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ U n X) ∧
        (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
        (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
        ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
          FreeFit X (fixedFreq β n) Λ (τ n) B → histLoss f X B ≤ U n X := by
  obtain ⟨K, hK, H⟩ := free_bound h
  obtain ⟨Λ₀, h8, hΛ₀⟩ := weight_large f hK hη
  refine ⟨Λ₀, h8, fun Λ hΛ => ?_⟩
  obtain ⟨β₀, hβ₀, H⟩ := H Λ (h8.trans hΛ) (η/2) (half_pos hη)
  refine ⟨β₀, hβ₀, fun β hβ τ hτ0 hτ => ?_⟩
  obtain ⟨U, u0, u1, u2, u3⟩ := H β hβ τ hτ0 hτ
  exact ⟨U, u0, u1, u2.mono fun n hn => hn.trans (hΛ₀ Λ hΛ), u3⟩

/-! ### The cross-validated number of frequencies -/

/-- **The number of frequencies from the data**, a fixed Λ ≥ 8 and all partitions. -/
theorem free_cv_fits (h : H1Density f) : ∃ K : ℝ, 0 < K ∧ ∀ Λ : ℝ, 8 ≤ Λ → ∀ η : ℝ, 0 < η →
    ∀ s : ∀ n : ℕ, (Fin n → ℝ) → Fin (cosLevels n), (∀ n, FreqSelect n (s n)) →
    ∀ τ : ℕ → ℝ, (∀ n, 0 ≤ τ n) → Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) →
      ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ U n X) ∧
        (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
        (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤
          (1 + 8 / Λ) * limitRisk f + K / Λ + η) ∧
        ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
          FreeFit X (2^(s n X : ℕ)) Λ (τ n) B → histLoss f X B ≤ U n X := by
  obtain ⟨K, hK, H⟩ := free_main h
  refine ⟨K, hK, fun Λ hΛ η hη s hs τ hτ0 hτ => ?_⟩
  obtain ⟨ρ, hρ, H⟩ := H Λ hΛ η hη
  obtain ⟨z1, z2⟩ := freq_small h hs
  obtain ⟨p1, p2⟩ := freq_pilot h hs
  refine H (fun n X => 2^(s n X : ℕ)) τ ?_ ?_ ?_ hτ0 hτ
  · filter_upwards [eventually_ge_atTop 1] with n hn X using freq_le hn (s n X)
  · filter_upwards [z2.eventually_le_const hρ] with n hn using ⟨z1 n, hn⟩
  · filter_upwards [p2.eventually_le_const hρ, eventually_ge_atTop 2] with n h1 hn
    exact ⟨(p1 n hn).const_mul _, by rwa [integral_const_mul]⟩

end OracleCount.FrequencyRule
