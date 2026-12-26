module

public import KernelSlope.Series
public import FrequencyRule.Window
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # The mean squared error of the slope of the reflected kernel estimate

`kernelPilot b X` is the kernel estimate with the kernel `refKernel b`. Its slope is a sine series, so its squared
error is a sum over the frequencies. For every sample size n, every b > 0 and every density in
H¹[0,1] the mean of ∫₀¹ (g_b' - f')² is at most 2 `biasSq f b` + 8/(n b³) (`slope_risk`), and the
squared bias tends to zero with b (`biasSq_tendsto`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule
variable {f : ℝ → ℝ} {b : ℝ} {n k : ℕ} {q : ℕ → ℝ}

/-- **The kernel estimate** n⁻¹ Σ_i K_b(y, X_i), with the Gaussian kernel reflected at 0 and 1. -/
def kernelPilot {n : ℕ} (b : ℝ) (X : Fin n → ℝ) (y : ℝ) : ℝ := (∑ i, refKernel b y (X i)) / n

/-- The coefficients of the estimate. -/
def pilotCoef {n : ℕ} (b : ℝ) (X : Fin n → ℝ) (k : ℕ) : ℝ := weight b k * empCoef X k

/-- The coefficients of its mean. -/
def meanCoef (f : ℝ → ℝ) (b : ℝ) (k : ℕ) : ℝ := weight b k * coef f k

/-- The coefficients of its noise. -/
def noiseCoef {n : ℕ} (f : ℝ → ℝ) (b : ℝ) (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  weight b k * (empCoef X k - coef f k)

/-- The squared error of the slope of the smoothed density. -/
def biasSq (f : ℝ → ℝ) (b : ℝ) : ℝ := sqDist (slopeSum (meanCoef f b)) (deriv f)

/-! ### Bounds for the coefficients -/

theorem empCoef_abs (X : Fin n → ℝ) (k : ℕ) : |empCoef X k| ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empCoef]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [empCoef, abs_div, abs_of_pos hn', div_le_iff₀ hn']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => cosB_abs k (X i)).trans ?_)
  simp [mul_comm]

theorem coef_abs (h : H1Density f) (k : ℕ) : |coef f k| ≤ 2 := by
  have := h.prob
  have e : coef f k = ∫ x, cosB k x ∂densLaw f := by rw [law_int h]; rfl
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2) (ae_of_all _ fun x => cosB_abs k x)).trans ?_
  simp

theorem dev_abs (h : H1Density f) (X : Fin n → ℝ) (k : ℕ) : |empCoef X k - coef f k| ≤ 4 :=
  (abs_sub _ _).trans (by linarith [empCoef_abs X k, coef_abs h k])

theorem pilot_fast (hb : 0 < b) (X : Fin n → ℝ) : Fast (pilotCoef b X) :=
  fast_weight hb (empCoef_abs X)

theorem mean_fast (h : H1Density f) (hb : 0 < b) : Fast (meanCoef f b) := fast_weight hb (coef_abs h)

theorem noise_fast (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) : Fast (noiseCoef f b X) :=
  fast_weight hb (dev_abs h X)

/-! ### The estimate as a series -/

theorem kernelPilot_eq (hb : 0 < b) (X : Fin n → ℝ) : kernelPilot b X = cosSum (pilotCoef b X) := by
  funext y
  have hs (i : Fin n) : Summable fun k : ℕ => weight b k * (cosB k y * cosB k (X i)) := by
    have := (fast_weight (a := fun k => cosB k (X i)) hb (fun k => cosB_abs k _)).summable_term
      cosB_abs y
    exact this.congr fun k => by ring
  simp only [kernelPilot, refKernel_series hb]
  rw [← Summable.tsum_finsetSum fun i _ => hs i, ← tsum_div_const]
  refine tsum_congr fun k => ?_
  rw [pilotCoef, empCoef, ← Finset.mul_sum, ← Finset.mul_sum]; ring

theorem kernelPilot_deriv (hb : 0 < b) (X : Fin n → ℝ) :
    deriv (kernelPilot b X) = slopeSum (pilotCoef b X) := by
  rw [kernelPilot_eq hb, (pilot_fast hb X).deriv_eq]

theorem kernelPilot_contDiff (hb : 0 < b) (X : Fin n → ℝ) : ContDiff ℝ 1 (kernelPilot b X) := by
  rw [contDiff_one_iff_deriv, kernelPilot_deriv hb]
  refine ⟨?_, (pilot_fast hb X).slope_cont⟩
  rw [kernelPilot_eq hb]
  exact fun x => ((pilot_fast hb X).deriv_cos x).differentiableAt

theorem kernelPilot_ac (hb : 0 < b) (X : Fin n → ℝ) :
    AbsolutelyContinuousOnInterval (kernelPilot b X) 0 1 :=
  (kernelPilot_contDiff hb X).contDiffOn.absolutelyContinuousOnInterval

/-- The slope is its mean plus noise. -/
theorem slope_split (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) (x : ℝ) :
    deriv (kernelPilot b X) x = slopeSum (meanCoef f b) x + slopeSum (noiseCoef f b X) x := by
  have h1 := ((mean_fast h hb).shift 1).summable_term sinB_abs x
  have h2 := ((noise_fast h hb X).shift 1).summable_term sinB_abs x
  simp only [pow_one] at h1 h2
  rw [kernelPilot_deriv hb, slopeSum, slopeSum, slopeSum, ← h1.tsum_add h2]
  exact tsum_congr fun k => by simp only [pilotCoef, meanCoef, noiseCoef]; ring

/-! ### Moments -/

/-- The mean of a weighted sum of the squared errors of the coefficients. -/
theorem noise_mean (h : H1Density f) (hn : 0 < n) (hq0 : ∀ k, 0 ≤ q k) (hq : Summable q) :
    Integrable (fun X : Fin n → ℝ => ∑' k, q k * (empCoef X k - coef f k) ^ 2) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, ∑' k, q k * (empCoef X k - coef f k) ^ 2 ∂sampleLaw f n ≤ 2 / n * ∑' k, q k := by
  have := h.prob
  have hb (X : Fin n → ℝ) (k : ℕ) : ‖q k * (empCoef X k - coef f k) ^ 2‖ ≤ q k * 16 := by
    rw [Real.norm_of_nonneg (mul_nonneg (hq0 k) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (hq0 k)
    rw [← sq_abs]
    nlinarith [dev_abs h X k, abs_nonneg (empCoef X k - coef f k)]
  have hc : Continuous fun X : Fin n → ℝ => ∑' k, q k * (empCoef X k - coef f k) ^ 2 :=
    continuous_tsum (fun k => by unfold empCoef; fun_prop) (hq.mul_right 16) fun k X => hb X k
  have hi (k : ℕ) := (dev_sq h hn k).1.const_mul (q k)
  have hm (k : ℕ) : ∫ X : Fin n → ℝ, q k * (empCoef X k - coef f k) ^ 2 ∂sampleLaw f n ≤
      2 / n * q k := by
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (dev_sq h hn k).2 (hq0 k)
  have hs : Summable fun k => ∫ X : Fin n → ℝ, q k * (empCoef X k - coef f k) ^ 2 ∂sampleLaw f n :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun X => mul_nonneg (hq0 k) (sq_nonneg _))
      hm (hq.mul_left _)
  constructor
  · refine Integrable.of_bound hc.aestronglyMeasurable (∑' k, q k * 16) (ae_of_all _ fun X => ?_)
    exact tsum_of_norm_bounded (hq.mul_right 16).hasSum (hb X)
  · rw [← integral_tsum_of_summable_integral_norm hi (hs.congr fun k => ?_), ← tsum_mul_left]
    · exact hs.tsum_le_tsum hm (hq.mul_left _)
    · exact integral_congr_ae (ae_of_all _ fun X =>
        (Real.norm_of_nonneg (mul_nonneg (hq0 k) (sq_nonneg _))).symm)

/-- The mean of the slope is `slopeSum (meanCoef f b)`. -/
theorem slope_mean (h : H1Density f) (hn : 0 < n) (hb : 0 < b) (x : ℝ) :
    ∫ X : Fin n → ℝ, deriv (kernelPilot b X) x ∂sampleLaw f n = slopeSum (meanCoef f b) x := by
  have := h.prob
  have hi (k : ℕ) := (devMean_integral (n := n) hn ((cosB_law h k).integrable one_le_two))
  simp only [← empCoef_dev h] at hi
  have hd (k : ℕ) : Integrable (fun X : Fin n → ℝ => empCoef X k) (sampleLaw f n) ∧
      ∫ X : Fin n → ℝ, empCoef X k ∂sampleLaw f n = coef f k := by
    have h1 : Integrable (fun X : Fin n → ℝ => empCoef X k) (sampleLaw f n) :=
      ((hi k).1.add (integrable_const (coef f k))).congr (ae_of_all _ fun X => by
        change devMean (densLaw f) (cosB k) X + coef f k = _
        rw [← empCoef_dev h]; ring)
    have h2 : ∫ X : Fin n → ℝ, (empCoef X k - coef f k) ∂sampleLaw f n = 0 := (hi k).2
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul] at h2
    exact ⟨h1, by linarith⟩
  have e (X : Fin n → ℝ) : deriv (kernelPilot b X) x =
      ∑' k : ℕ, -(Real.pi * k * weight b k) * sinB k x * empCoef X k := by
    rw [kernelPilot_deriv hb]; exact tsum_congr fun k => by rw [pilotCoef]; ring
  simp only [e]
  have hq := ((weight_summable hb 1).mul_right 2)
  rw [← integral_tsum_of_summable_integral_norm fun k => (hd k).1.const_mul _]
  · refine tsum_congr fun k => ?_
    rw [integral_const_mul, (hd k).2, meanCoef]; ring
  · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun X => norm_nonneg _) (fun k => ?_)
      (hq.mul_right 2)
    refine (integral_mono_of_nonneg (ae_of_all _ fun X => norm_nonneg _)
      (integrable_const ((Real.pi * k) ^ 1 * weight b k * 2 * 2)) (ae_of_all _ fun X => ?_)).trans
      (by rw [integral_const, probReal_univ, one_smul])
    have h1 := weight_pos b k
    have h2 := sinB_abs k x
    have h3 := empCoef_abs X k
    have h4 : 0 ≤ Real.pi * k * weight b k := by positivity
    simp only [Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg h4, pow_one]
    gcongr

/-- **The noise of the slope.** Its mean energy is at most 4/(n b³). -/
theorem noise_slope (h : H1Density f) (hn : 0 < n) (hb : 0 < b) :
    Integrable (fun X : Fin n → ℝ => ∫ x in (0:ℝ)..1, slopeSum (noiseCoef f b X) x ^ 2)
      (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, (∫ x in (0:ℝ)..1, slopeSum (noiseCoef f b X) x ^ 2) ∂sampleLaw f n ≤
      4 / (n * b ^ 3) := by
  obtain ⟨h1, h2⟩ := weight_power hb 0
  simp only [zero_add, pow_one, mul_zero] at h1 h2
  have e (X : Fin n → ℝ) : ∫ x in (0:ℝ)..1, slopeSum (noiseCoef f b X) x ^ 2 =
      ∑' k, (Real.pi * k) ^ 2 * weight b k ^ 2 * (empCoef X k - coef f k) ^ 2 := by
    rw [← (noise_fast h hb X).slope_energy.tsum_eq]
    exact tsum_congr fun k => by rw [noiseCoef]; ring
  simp only [e]
  obtain ⟨h3, h4⟩ := noise_mean h hn (fun k => by positivity) h1
  refine ⟨h3, h4.trans ?_⟩
  calc _ ≤ 2 / n * (powC 1 / b ^ 3) := by gcongr
    _ = _ := by rw [div_mul_div_comm]; norm_num [powC]

/-! ### The bias -/

theorem slope_summable (h : H1Density f) : Summable fun k : ℕ => (Real.pi * k * coef f k) ^ 2 := by
  have h0 : Fast fun _ => (0:ℝ) := fun p => by simp
  refine (slope_dist h (deriv_memLp h) h0).summable.congr fun k => ?_
  ring

theorem biasSq_eq (h : H1Density f) (hb : 0 < b) :
    HasSum (fun k : ℕ => (1 - weight b k) ^ 2 * (Real.pi * k * coef f k) ^ 2) (biasSq f b) :=
  (slope_dist h (deriv_memLp h) (mean_fast h hb)).congr_fun fun k => by rw [meanCoef]; ring

theorem biasSq_nonneg (f : ℝ → ℝ) (b : ℝ) : 0 ≤ biasSq f b := sqDist_nonneg _ _

/-- **The bias of the slope tends to zero**, for every density in H¹[0,1]. -/
theorem biasSq_tendsto (h : H1Density f) : Tendsto (biasSq f) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun b => ∑' k : ℕ, (1 - weight b k) ^ 2 * (Real.pi * k * coef f k) ^ 2)
      (𝓝[>] 0) (𝓝 (∑' _ : ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence (slope_summable h) (fun k => ?_)
      (Eventually.of_forall fun b k => ?_)
    · have hc : Continuous fun b => (1 - weight b k) ^ 2 * (Real.pi * k * coef f k) ^ 2 := by
        unfold weight; fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [weight] using this
    · rw [Real.norm_of_nonneg (by positivity)]
      have h1 := weight_pos b k
      have h2 := weight_le_one b k
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  rw [tsum_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb using (biasSq_eq h hb).tsum_eq

/-! ### The risk -/

theorem slope_error_le (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) :
    sqDist (deriv (kernelPilot b X)) (deriv f) ≤
      2 * biasSq f b + 2 * ∫ x in (0:ℝ)..1, slopeSum (noiseCoef f b X) x ^ 2 := by
  rw [kernelPilot_deriv hb]
  refine hasSum_le (fun k => ?_) (slope_dist h (deriv_memLp h) (pilot_fast hb X))
    (((slope_dist h (deriv_memLp h) (mean_fast h hb)).mul_left 2).add
      ((noise_fast h hb X).slope_energy.mul_left 2))
  have e : pilotCoef b X k - coef f k = (meanCoef f b k - coef f k) + noiseCoef f b X k := by
    simp only [pilotCoef, meanCoef, noiseCoef]; ring
  rw [e]
  have : 0 ≤ (Real.pi * k) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg this (sq_nonneg ((meanCoef f b k - coef f k) - noiseCoef f b X k))]

theorem error_continuous (h : H1Density f) (hb : 0 < b) :
    Continuous fun X : Fin n → ℝ => sqDist (deriv (kernelPilot b X)) (deriv f) := by
  have e (X : Fin n → ℝ) : sqDist (deriv (kernelPilot b X)) (deriv f) =
      ∑' k : ℕ, (Real.pi * k) ^ 2 * (pilotCoef b X k - coef f k) ^ 2 := by
    rw [kernelPilot_deriv hb, (slope_dist h (deriv_memLp h) (pilot_fast hb X)).tsum_eq]
  simp only [e]
  have hw := (weight_power hb 0).1
  simp only [zero_add, pow_one] at hw
  refine continuous_tsum (u := fun k : ℕ => 8 * ((Real.pi * k) ^ 2 * weight b k ^ 2) +
    2 * (Real.pi * k * coef f k) ^ 2) (fun k => by unfold pilotCoef empCoef; fun_prop)
    ((hw.mul_left 8).add ((slope_summable h).mul_left 2)) fun k X => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : pilotCoef b X k ^ 2 ≤ 4 * weight b k ^ 2 := by
    have := empCoef_abs X k
    rw [pilotCoef, mul_pow, mul_comm, ← sq_abs (empCoef X k)]
    gcongr; nlinarith [abs_nonneg (empCoef X k)]
  have h0 : 0 ≤ (Real.pi * k) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg h0 (sq_nonneg (pilotCoef b X k + coef f k)), mul_le_mul_of_nonneg_left h1 h0]

/-- **The risk of the slope** at every sample size and every bandwidth. -/
theorem slope_risk (h : H1Density f) (hn : 0 < n) (hb : 0 < b) :
    Integrable (fun X : Fin n → ℝ => sqDist (deriv (kernelPilot b X)) (deriv f)) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, sqDist (deriv (kernelPilot b X)) (deriv f) ∂sampleLaw f n ≤
      2 * biasSq f b + 8 / (n * b ^ 3) := by
  have := h.prob
  obtain ⟨h1, h2⟩ := noise_slope h hn hb
  have h3 := (integrable_const (μ := sampleLaw f n) (2 * biasSq f b)).add (h1.const_mul 2)
  have h4 : Integrable (fun X : Fin n → ℝ => sqDist (deriv (kernelPilot b X)) (deriv f))
      (sampleLaw f n) := by
    refine h3.mono' (error_continuous h hb).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (sqDist_nonneg _ _)]
    exact slope_error_le h hb X
  refine ⟨h4, (integral_mono h4 h3 fun X => slope_error_le h hb X).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (h1.const_mul 2), integral_const, integral_const_mul]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have e : (8:ℝ) / (n * b ^ 3) = 2 * (4 / (n * b ^ 3)) := by ring
  rw [e]; gcongr

/-- **Corollary 3, the slope.** If b_n → 0 and n b_n³ → ∞ the slope of the kernel estimate is
consistent in L², for every density in H¹[0,1]. -/
theorem kernel_slope_consistent (h : H1Density f) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hb0 : Tendsto b atTop (𝓝 0)) (hnb : Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop) :
    Tendsto (fun n : ℕ => ∫ X : Fin n → ℝ,
      (∫ x in (0:ℝ)..1, (deriv (kernelPilot (b n) X) x - deriv f x) ^ 2) ∂sampleLaw f n)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => biasSq f (b n)) atTop (𝓝 0) :=
    (biasSq_tendsto h).comp (tendsto_nhdsWithin_iff.2 ⟨hb0, Eventually.of_forall hb⟩)
  have h2 : Tendsto (fun n : ℕ => 2 * biasSq f (b n) + 8 / (n * b n ^ 3)) atTop (𝓝 0) := by
    simpa using (h1.const_mul 2).add (hnb.const_div_atTop 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n => integral_nonneg fun X => sqDist_nonneg _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (slope_risk h hn (hb n)).2

end OracleCount.KernelSlope
