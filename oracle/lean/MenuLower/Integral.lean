module

public import MenuLower.Model
public import ScoreWeight.Base

/-! # The integral of the priced value

For large T and k the integral over x of the least priced value, per unit length, is at least the
free constant plus the integral of the gain, up to any ς > 0. For τ → 0 the gain is about τ times
the score weight. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open SharpRisk GeneralPilot GridGeneral

variable {f g : ℝ → ℝ} {T k : ℕ} {κ τ μ : ℝ}

/-- The integrand of the free constant. -/
def freeF (f g : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |g x|)^(2/3:ℝ)

/-- The gain at price τ³. -/
def gainF (κ τ : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := min (κ * freeF f g x) (τ * scoreWeight f g x)

theorem freeF_nonneg (hD : Dens f g) (x : ℝ) : 0 ≤ freeF f g x :=
  Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _

theorem score_nonneg (hD : Dens f g) (x : ℝ) : 0 ≤ scoreWeight f g x :=
  mul_nonneg (Real.rpow_nonneg (hD.nonneg x) _) (Real.rpow_nonneg (abs_nonneg _) _)

theorem score_int (hD : Dens f g) : Integrable (scoreWeight f g) unitVol :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (scoreWeight_int hD)

theorem freeF_int (hD : Dens f g) : Integrable (freeF f g) unitVol := by
  have hm := dens_aemeas hD
  have hc : Integrable (fun x => f x ^ 2) unitVol := ((hD.cont.pow 2).intervalIntegrable 0 1).1
  refine (((integrable_const (1:ℝ)).add hc).add (dens_sq_int hD)).mono'
    ((hm.snd.mul hm.fst).pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h0 : 0 ≤ f x * |g x| := mul_nonneg (hD.nonneg x) (abs_nonneg _)
  have h2 : (f x * |g x|)^(2/3:ℝ) ≤ 1 + f x * |g x| := by
    rcases le_total (f x * |g x|) 1 with h | h
    · linarith [Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)]
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
      rw [Real.rpow_one] at this; linarith
  rw [Real.norm_of_nonneg (freeF_nonneg hD x)]
  simp only [Pi.add_apply, freeF]
  nlinarith [sq_nonneg (f x - |g x|), sq_abs (g x), sq_nonneg (f x), sq_nonneg (g x)]

theorem gainF_nonneg (hD : Dens f g) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (x : ℝ) : 0 ≤ gainF κ τ f g x :=
  le_min (mul_nonneg hκ (freeF_nonneg hD x)) (mul_nonneg hτ (score_nonneg hD x))

theorem gainF_int (hD : Dens f g) (κ τ : ℝ) : Integrable (gainF κ τ f g) unitVol :=
  ((freeF_int hD).const_mul κ).inf ((score_int hD).const_mul τ)

/-- The gain is about τ times the score weight for small τ. -/
theorem gain_small (hD : Dens f g) (hκ : 0 < κ) {e : ℝ} (he : 0 < e) : ∀ᶠ τ : ℝ in 𝓝[>] 0,
    τ * (∫ x, scoreWeight f g x ∂unitVol - e) ≤ ∫ x, gainF κ τ f g x ∂unitVol := by
  have hlim : Tendsto (fun τ : ℝ => ∫ x, τ⁻¹ * gainF κ τ f g x ∂unitVol) (𝓝[>] 0)
      (𝓝 (∫ x, scoreWeight f g x ∂unitVol)) := by
    refine tendsto_integral_filter_of_dominated_convergence (scoreWeight f g)
      (Eventually.of_forall fun τ => ((gainF_int hD κ τ).const_mul _).aestronglyMeasurable) ?_
      (score_int hD) ?_
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ : 0 < τ := hτ
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (inv_pos.2 hτ).le (gainF_nonneg hD hκ.le hτ.le x)),
        inv_mul_le_iff₀ hτ]
      exact min_le_right _ _
    · filter_upwards [level_one hD 0] with x hx
      refine tendsto_const_nhds.congr' ?_
      have hS := score_nonneg hD x
      rcases (freeF_nonneg hD x).eq_or_lt with h0 | h0
      · have h1 : f x * |g x| = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos ((mul_nonneg (hD.nonneg x) (abs_nonneg _)).lt_of_ne'
            hne) _).ne h0
        have h2 : g x = 0 := by
          rcases mul_eq_zero.1 h1 with h | h
          exacts [hx h, abs_eq_zero.1 h]
        have h3 : scoreWeight f g x = 0 := by
          rw [scoreWeight, h2, abs_zero, Real.zero_rpow (by norm_num), mul_zero]
        exact Eventually.of_forall fun τ => by simp [gainF, h3, ← h0]
      · have h1 : 0 < κ * freeF f g x / (scoreWeight f g x + 1) := by positivity
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)]
          with τ hτ h2
        have hτ : 0 < τ := hτ
        have h2 := (lt_div_iff₀ (by positivity)).1 (show τ < _ from h2)
        rw [gainF, min_eq_right (by linarith)]
        field_simp
  filter_upwards [hlim.eventually_const_lt (show _ - e < _ by linarith), self_mem_nhdsWithin]
    with τ h1 hτ
  have hτ : 0 < τ := hτ
  rw [integral_const_mul] at h1
  have := mul_le_mul_of_nonneg_left h1.le hτ.le
  rwa [mul_inv_cancel_left₀ hτ.ne'] at this

/-! ### The priced value -/

theorem modelPrice_nonneg (hT : 0 < T) (hk : 0 < k) (hμ : 0 ≤ μ) (hD : Dens f g) (x : ℝ) :
    0 ≤ modelPrice T k μ |g x| (f x) :=
  le_trans (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg sharpC_nonneg (freeF_nonneg hD x)))
    (modelPrice_free hT hk hμ (abs_nonneg _) (hD.nonneg x))

/-- Measurable, as a limit of step functions. -/
theorem modelPrice_int (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hμ : 0 ≤ μ) :
    Integrable (fun x => modelPrice T k μ |g x| (f x)) unitVol := by
  have hm : AEStronglyMeasurable (fun x => modelPrice T k μ |g x| (f x)) unitVol :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (step_measurable (blockPrice f T k μ n) (blocks T n)).aestronglyMeasurable)
      (blockPrice_limit hD hT hk μ)
  have hf : Integrable f unitVol := (hD.cont.intervalIntegrable 0 1).1
  refine (((dens_sq_int hD).mul_const ((T:ℝ)^3)).div_const 12 |>.add hf).mono' hm
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (modelPrice_nonneg hT hk hμ hD x)]
  have := modelPrice_le hT hk μ |g x| (hD.nonneg x)
  rwa [sq_abs] at this

/-- The integral of the priced value for all large T and k. -/
theorem price_large : ∃ κ > 0, ∃ c > 0, ∀ {f g : ℝ → ℝ}, Dens f g → ∀ {τ ς : ℝ}, 0 < τ → 0 < ς →
    ∃ q : ℕ, 0 < q ∧ ∀ T k : ℕ, q ≤ T → q ≤ k →
      sharpC * (∫ x, freeF f g x ∂unitVol) + c * (∫ x, gainF κ τ f g x ∂unitVol) - ς ≤
        (∫ x in (0:ℝ)..1, modelPrice T k (τ^3) |g x| (f x)) / T := by
  obtain ⟨κ, hκ, c, hc, H⟩ := modelPrice_gain
  refine ⟨κ, hκ, c, hc, fun {f g} hD {τ ς} hτ hς => ?_⟩
  by_contra! hcon
  choose T k hT hk hbad using fun q : ℕ => hcon (q+1) q.succ_pos
  have hT0 (q : ℕ) : 0 < T q := by have := hT q; omega
  have hk0 (q : ℕ) : 0 < k q := by have := hk q; omega
  have hT0' (q : ℕ) : (0:ℝ) < T q := by exact_mod_cast hT0 q
  have hμ : 0 ≤ τ^3 := by positivity
  let L (x : ℝ) : ℝ := sharpC * freeF f g x + c * gainF κ τ f g x
  let P (q : ℕ) (x : ℝ) : ℝ := modelPrice (T q) (k q) (τ^3) |g x| (f x) / T q
  have hLi : Integrable L unitVol :=
    ((freeF_int hD).const_mul _).add ((gainF_int hD κ τ).const_mul _)
  have hPi (q : ℕ) : Integrable (P q) unitVol := (modelPrice_int hD (hT0 q) (hk0 q) hμ).div_const _
  have hL0 (x : ℝ) : 0 ≤ L x := add_nonneg (mul_nonneg sharpC_nonneg (freeF_nonneg hD x))
    (mul_nonneg hc.le (gainF_nonneg hD hκ.le hτ.le x))
  have hP0 (q : ℕ) (x : ℝ) : 0 ≤ P q x :=
    div_nonneg (modelPrice_nonneg (hT0 q) (hk0 q) hμ hD x) (hT0' q).le
  have hlim : Tendsto (fun q => ∫ x, min (P q x) (L x) ∂unitVol) atTop
      (𝓝 (∫ x, L x ∂unitVol)) := by
    refine tendsto_integral_of_dominated_convergence L
      (fun q => ((hPi q).inf hLi).aestronglyMeasurable) hLi
      (fun q => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (le_min (hP0 q x) (hL0 x))]; exact min_le_right _ _
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      have hle : ∀ᶠ q in atTop, L x ≤ P q x := by
        rcases (hD.nonneg x).eq_or_lt with hb | hb
        · refine Eventually.of_forall fun q => le_trans (le_of_eq ?_) (hP0 q x)
          have h1 : freeF f g x = 0 := by
            rw [freeF, ← hb, zero_mul, Real.zero_rpow (by norm_num)]
          have h2 : scoreWeight f g x = 0 := by
            rw [scoreWeight, ← hb, Real.zero_rpow (by norm_num), zero_mul]
          simp [L, gainF, h1, h2]
        · rcases (abs_nonneg (g x)).eq_or_lt with ha | ha
          · refine Eventually.of_forall fun q => le_trans (le_of_eq ?_) (hP0 q x)
            have h1 : freeF f g x = 0 := by
              rw [freeF, ← ha, mul_zero, Real.zero_rpow (by norm_num)]
            have h2 : scoreWeight f g x = 0 := by
              rw [scoreWeight, ← ha, Real.zero_rpow (by norm_num), mul_zero]
            simp [L, gainF, h1, h2]
          · obtain ⟨q₀, hq⟩ := H ha hb hτ
            filter_upwards [eventually_ge_atTop q₀] with q hq0
            have h1 := hq (T q) (k q) (by have := hT q; omega) (by have := hk q; omega)
            simp only [P]
            rw [le_div_iff₀ (hT0' q), mul_comm]
            exact h1
      filter_upwards [hle] with q h1 using (min_eq_right h1).symm
  obtain ⟨q, hq⟩ := (hlim.eventually_const_lt (show _ - ς < _ by linarith)).exists
  have h1 : ∫ x, min (P q x) (L x) ∂unitVol ≤ ∫ x, P q x ∂unitVol :=
    integral_mono ((hPi q).inf hLi) (hPi q) fun x => min_le_left _ _
  have h2 : ∫ x, P q x ∂unitVol =
      (∫ x in (0:ℝ)..1, modelPrice (T q) (k q) (τ^3) |g x| (f x)) / T q := by
    rw [integral_div, intervalIntegral.integral_of_le zero_le_one]; rfl
  have h3 : ∫ x, L x ∂unitVol = sharpC * (∫ x, freeF f g x ∂unitVol) +
      c * (∫ x, gainF κ τ f g x ∂unitVol) := by
    rw [integral_add ((freeF_int hD).const_mul _) ((gainF_int hD κ τ).const_mul _),
      integral_const_mul, integral_const_mul]
  have h4 := hbad q
  rw [← h2, ← h3] at h4
  linarith

end OracleCount.MenuLower
