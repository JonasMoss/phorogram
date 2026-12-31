module

public import TautString.SlopeRisk
public import TautString.Loss

/-! # The histogram is close to the slope in mean

`hist_near`: n^{2/3} E ∫ (h-s)² → 0. This is `IsString.hist_loss` in mean: E ∫ R² is of order
(nε)^{-2}, and the error of the slope is at most K(X) with E K = o(n^{-1/6}), while ε is of order at
most n^{-1/2}. `rule_risk` transfers the risk of the slope to the histogram. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {lo hi : ℕ → ℝ} {S H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} {x : ℝ}

/-- For large n, S n and H n are measurable and equal the slope and the histogram of a string for
almost every sample. The radius of the string is between lo n and hi n and may depend on the
sample. -/
def HistOf (f : ℝ → ℝ) (lo hi : ℕ → ℝ) (S H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∀ᶠ n in atTop, Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2) ∧
    Measurable (fun p : (Fin n → ℝ) × ℝ => H n p.1 p.2) ∧
    ∀ᵐ X ∂sampleLaw f n, ∃ r ∈ Icc (lo n) (hi n), ∃ B v, IsString X r B v ∧ (∀ x, stepFn B v x = S n X x) ∧
      ∀ x, tautHist X B v x = H n X x

theorem HistOf.slope (h : HistOf f lo hi S H) : SlopeOf f lo hi S :=
  h.mono fun _ ⟨h1, _, h2⟩ => ⟨h1, h2.mono fun _ ⟨r, hr, B, v, h3, h4, _⟩ => ⟨r, hr, B, v, h3, h4⟩⟩

/-- **Section 6 in mean.** -/
theorem hist_near (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr' : Radius hi)
    (hS : HistOf f lo hi S H) :
    (∀ᶠ n in atTop, Integrable (fun p : (Fin n → ℝ) × ℝ => (H n p.1 p.2 - S n p.1 p.2)^2)
      ((sampleLaw f n).prod unitVol)) ∧
    Tendsto (fun n => cube n^2 * ∫ p, (H n p.1 p.2 - S n p.1 p.2)^2 ∂(sampleLaw f n).prod unitVol)
      atTop (𝓝 0) := by
  have := hf.prob
  obtain ⟨Z, -, herr⟩ := string_errors hf hp hl hr'
  obtain ⟨C, N₀, hC, -, hR⟩ := noise_integral hf (k := 2) le_rfl
  obtain ⟨k, τ, -, hτ0, hτk, hpm⟩ := hp
  obtain ⟨_, _, _, hln⟩ := hl.basic
  obtain ⟨c, hc, -, hεn⟩ := hr'.basic
  have key : ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      Integrable (fun p : (Fin n → ℝ) × ℝ => (H n p.1 p.2 - S n p.1 p.2)^2)
        ((sampleLaw f n).prod unitVol) ∧
      cube n^2 * ∫ p, (H n p.1 p.2 - S n p.1 p.2)^2 ∂(sampleLaw f n).prod unitVol ≤
        C*(cube n*(1/(n*lo n)))^2 + (16*k+8)*(c*η) := by
    intro η hη
    filter_upwards [herr η hη, hS, hln, hεn, hl.eventually_large N₀, eventually_ge_atTop 2]
      with n ⟨K, _, k2, k3, _, k5, _, k7⟩ ⟨s1, s2, s3⟩ ⟨e1, e2, _⟩ ⟨_, _, e3⟩ hN hn
    have hn0 : 0 < n := by omega
    have ht := sixth_pos hn0
    obtain ⟨r1, r2⟩ := hR n hn (lo n) hN.1
    have hm : Measurable (fun p : (Fin n → ℝ) × ℝ => (H n p.1 p.2 - S n p.1 p.2)^2) :=
      (s2.sub s1).pow_const 2
    let ν (X : Fin n → ℝ) : ℝ := ∫ x in (0:ℝ)..1, noise f X (lo n) x^2
    have hν : Integrable ν (sampleLaw f n) := by
      refine r1.integral_prod_left.congr (ae_of_all _ fun X => ?_)
      simp only [ν]; rw [intervalIntegral.integral_of_le zero_le_one]
    have hb : ∀ᵐ X ∂sampleLaw f n, Integrable (fun x => (H n X x - S n X x)^2) unitVol ∧
        ∫ x, (H n X x - S n X x)^2 ∂unitVol ≤ ν X + (16*k+8)*(hi n*K X) := by
      filter_upwards [k7, s3, good_ae hf n, r1.prod_right_ae] with X h1 ⟨r, hr, B, v, h2, h3, h4⟩ hG h5
      have hr0 : 0 < r := e1.trans_le hr.1
      have hq := h1 r hr B v h2
      simp only [← h3, ← h4]
      refine ⟨((stepFn_memLp B _).sub (stepFn_memLp B v)).integrable_sq, ?_⟩
      have h6 := h2.hist_loss hG.2 hn0 (sample_noisy hf hG.1 (e2.trans_le hr.1) one_pos
        (modulus_spec hf zero_le_one)) (sample_dom hf hG.1 (e2.trans_le hr.1)) hr0 hτ0 hτk hpm
        (fun e he x hx => (hq e he x hx).1) (ρ := fun x => noise f X (lo n) x^2)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h5) (fun x hx =>
          pow_le_pow_left₀ noise_nonneg (noise_anti hf hG.1 hx e2 hr.1) 2)
      rw [intervalIntegral.integral_of_le zero_le_one] at h6
      refine h6.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hr.2 (k2 X)) (by positivity)) _)
    have hbi : Integrable (fun X => ν X + (16*k+8)*(hi n*K X)) (sampleLaw f n) :=
      hν.add ((k3.const_mul _).const_mul _)
    have hI : Integrable (fun p : (Fin n → ℝ) × ℝ => (H n p.1 p.2 - S n p.1 p.2)^2)
        ((sampleLaw f n).prod unitVol) := by
      refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hb.mono fun X h => h.1, ?_⟩
      refine hbi.mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hb] with X h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h.2
    refine ⟨hI, ?_⟩
    rw [integral_prod _ hI]
    have h7 : ∫ X, ∫ x, (H n X x - S n X x)^2 ∂unitVol ∂sampleLaw f n ≤
        C*(1/(n*lo n))^2 + (16*k+8)*(hi n*∫ X, K X ∂sampleLaw f n) := by
      refine (integral_mono_ae hI.integral_prod_left hbi (hb.mono fun X h => h.2)).trans ?_
      rw [integral_add hν ((k3.const_mul _).const_mul _), integral_const_mul, integral_const_mul]
      exact add_le_add_left r2 _
    have h8 : cube n^2*(hi n*∫ X, K X ∂sampleLaw f n) ≤ c*η := by
      have : cube n^2*(hi n*∫ X, K X ∂sampleLaw f n) =
          (hi n*√(n:ℝ))*(sixth n*∫ X, K X ∂sampleLaw f n) := by
        rw [← sixth_cube, ← sixth_sq]; ring
      rw [this]
      exact mul_le_mul e3 k5 (mul_nonneg ht.le (integral_nonneg k2)) hc.le
    calc _ ≤ cube n^2*(C*(1/(n*lo n))^2 + (16*k+8)*(hi n*∫ X, K X ∂sampleLaw f n)) := by gcongr
      _ = C*(cube n*(1/(n*lo n)))^2 + (16*k+8)*(cube n^2*(hi n*∫ X, K X ∂sampleLaw f n)) := by ring
      _ ≤ _ := by gcongr
  refine ⟨(key 1 one_pos).mono fun n h => h.1, ?_⟩
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have h1 := (((rate_noise hl).pow 2).const_mul C)
  rw [zero_pow two_ne_zero, mul_zero] at h1
  obtain ⟨M, hM⟩ := ((key (δ/(2*((16*k+8)*c))) (by positivity)).and
    (h1.eventually_lt_const (show 0 < δ/2 by positivity))).exists_forall_of_atTop
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨⟨_, h2⟩, h3⟩ := hM n hn.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _))]
  have h4 : (16*k+8)*(c*(δ/(2*((16*k+8)*c)))) = δ/2 := by field_simp
  rw [h4] at h2
  linarith

/-- If c_n - b_n is at most (1+1/η) a_n + η b_n for every η > 0, and a_n → 0, then c_n and b_n have
the same limit. -/
theorem tendsto_of_close {a b c : ℕ → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 l)) (hl : 0 ≤ l)
    (h : ∀ η > 0, ∀ᶠ n in atTop, |c n - b n| ≤ (1+1/η)*a n + η*b n) : Tendsto c atTop (𝓝 l) := by
  have h1 : Tendsto (fun n => c n - b n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro δ hδ
    let η := δ/(2*(l+1))
    have hη : 0 < η := by positivity
    have h2 := (ha.const_mul (1+1/η)).add (hb.const_mul η)
    have h3 : (1+1/η)*0 + η*l < δ := by
      have : η*(2*(l+1)) = δ := by simp only [η]; field_simp
      nlinarith
    obtain ⟨M, hM⟩ := ((h η hη).and (h2.eventually_lt_const h3)).exists_forall_of_atTop
    exact ⟨M, fun n hn => by
      rw [Real.dist_eq, sub_zero]; exact (hM n hn.le).1.trans_lt (hM n hn.le).2⟩
  simpa using h1.add hb

/-- Squares of close numbers are close. -/
theorem sq_close {η : ℝ} (hη : 0 < η) (t s y : ℝ) :
    |(t-y)^2 - (s-y)^2| ≤ (1+1/η)*(t-s)^2 + η*(s-y)^2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = t - s := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = s - y := ⟨_, rfl⟩
  have h5 : t - y = a + b := by rw [ha, hb]; ring
  rw [← ha, ← hb, h5]
  have h6 : (1+1/η)*a^2 + η*b^2 = a^2 + (a^2/η + η*b^2) := by ring
  have h7 : 2*|a*b| ≤ a^2/η + η*b^2 := by
    have h8 : a^2/η + η*b^2 - 2*|a*b| = (|a| - η*|b|)^2/η := by
      rw [abs_mul, ← sq_abs a, ← sq_abs b]; field_simp; ring
    have : 0 ≤ (|a| - η*|b|)^2/η := by positivity
    linarith
  rw [h6, show (a+b)^2 - b^2 = a^2 + 2*(a*b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg a), abs_mul, abs_two]
  linarith

theorem roughness_nonneg (hf : H1Density f) : 0 ≤ roughness f :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    Real.rpow_nonneg (mul_nonneg (hf.nonneg x hx) (abs_nonneg _)) _

/-- **The risk of the slope and of the histogram**, on the product space. -/
theorem rule_risk (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr' : Radius hi)
    (hS : HistOf f lo hi S H) (T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (hT : T = S ∨ T = H) :
    (∀ᶠ n in atTop, Integrable (fun p : (Fin n → ℝ) × ℝ => (T n p.1 p.2 - ext f p.2)^2)
      ((sampleLaw f n).prod unitVol)) ∧
    Tendsto (fun n => cube n^2 * ∫ p, (T n p.1 p.2 - ext f p.2)^2 ∂(sampleLaw f n).prod unitVol)
      atTop (𝓝 (tautG * roughness f)) := by
  have := hf.prob
  obtain ⟨h1, h2⟩ := slope_risk hf hp hl hr' hS.slope
  simp only [sq_abs] at h1
  have hs2 : Tendsto (fun n => cube n^2 * ∫ p, (S n p.1 p.2 - ext f p.2)^2
      ∂(sampleLaw f n).prod unitVol) atTop (𝓝 (tautG * roughness f)) := by
    refine h2.congr' (h1.mono fun n h => ?_)
    beta_reduce
    rw [integral_prod_symm _ h.1]
    simp only [pointRisk, sq_abs]
    rw [integral_const_mul]
  rcases hT with rfl | rfl
  · exact ⟨h1.mono fun n h => h.1, hs2⟩
  obtain ⟨h3, h4⟩ := hist_near hf hp hl hr' hS
  have hi : ∀ᶠ n in atTop, Integrable (fun p : (Fin n → ℝ) × ℝ => (T n p.1 p.2 - ext f p.2)^2)
      ((sampleLaw f n).prod unitVol) := by
    filter_upwards [h1, h3, hS] with n ⟨i1, _⟩ i2 ⟨m1, m2, _⟩
    refine ((i2.const_mul 2).add (i1.const_mul 2)).mono' ((m2.sub
      (hf.dens.cont.measurable.comp measurable_snd)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (T n p.1 p.2 - S n p.1 p.2 - (S n p.1 p.2 - ext f p.2))]
  refine ⟨hi, tendsto_of_close h4 hs2 (mul_nonneg tautG_pos.le (roughness_nonneg hf)) fun η hη => ?_⟩
  filter_upwards [h1, h3, hi] with n ⟨i1, _⟩ i2 i3
  have e (a b : ℝ) : (1+1/η)*(cube n^2*a) + η*(cube n^2*b) = cube n^2*((1+1/η)*a + η*b) := by ring
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (cube n)), e, ← integral_sub i3 i1]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) (i1.const_mul _)]
  exact (abs_integral_le_integral_abs).trans (integral_mono (i3.sub i1).abs
    ((i2.const_mul _).add (i1.const_mul _)) fun p => sq_close hη _ _ _)

end OracleCount.TautString
