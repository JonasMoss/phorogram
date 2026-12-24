module

public import LineSlope.CapSharp

/-! # Any bandwidth in a window

Normal kernels form a semigroup, so the noise of the slope of the kernel estimate does not grow with
the bandwidth (`band_noise_mono`). Hence the slope is consistent for every bandwidth between lo n and
hi n at once, if hi n → 0 and n (lo n)³ → ∞. The bandwidth may depend on the sample in any way.

`any_band_sharp`: the constant of the oracle for every such choice. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk FrequencyRule
variable {f u : ℝ → ℝ} {b c h t : ℝ} {n : ℕ}

/-! ### The semigroup -/

theorem gauss_total (hb : 0 < b) : ∫ x, gaussKernel b x = 1 := by
  have h2 := KernelCv.scaled_col KernelCv.gauss_symKernel hb 0
  simp only [scaled_gauss, sub_zero] at h2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gaussKernel_nonneg hb.le))
    (gaussKernel_integrable hb).aestronglyMeasurable, h2, ENNReal.toReal_one]

theorem gauss_conv (hb : 0 < b) (hc : 0 < c) (x t : ℝ) :
    ∫ y, gaussKernel c (x - y) * gaussKernel b (y - t) = gaussKernel √(b ^ 2 + c ^ 2) (x - t) := by
  set a := √(b ^ 2 + c ^ 2) with ha
  have h0 : 0 < b ^ 2 + c ^ 2 := by positivity
  have ha0 : 0 < a := Real.sqrt_pos.mpr h0
  have haa : a ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt h0.le
  have hs : 0 < b * c / a := by positivity
  set m := (b ^ 2 * x + c ^ 2 * t) / a ^ 2
  have key (y : ℝ) : gaussKernel c (x - y) * gaussKernel b (y - t) =
      gaussKernel a (x - t) * gaussKernel (b * c / a) (y - m) := by
    have e1 : -((x - y) / c) ^ 2 / 2 + -((y - t) / b) ^ 2 / 2 =
        -((x - t) / a) ^ 2 / 2 + -((y - m) / (b * c / a)) ^ 2 / 2 := by
      have e2 : ((y - m) / (b * c / a)) ^ 2 = a ^ 2 * (y - m) ^ 2 / (b ^ 2 * c ^ 2) := by
        field_simp
      have e3 : ((x - t) / a) ^ 2 = (x - t) ^ 2 / a ^ 2 := div_pow _ _ _
      have e4 : m = (b ^ 2 * x + c ^ 2 * t) / (b ^ 2 + c ^ 2) := by rw [← haa]
      rw [e2, e3, haa, e4]
      field_simp; ring
    simp only [gaussKernel]
    rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, e1]
    congr 1
    field_simp
  simp_rw [key]
  rw [integral_const_mul, integral_sub_right_eq_self (gaussKernel (b * c / a)) m, gauss_total hs,
    mul_one]

/-! ### The kernel estimate -/

/-- The kernel estimate. -/
def gaussEst {n : ℕ} (b : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ := (∑ k, gaussKernel b (x - X k)) / n

theorem gaussEst_deriv (b : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (gaussEst b X) (gaussSlope b X x) x :=
  (HasDerivAt.fun_sum fun k _ => gauss_deriv_sub b x (X k)).div_const _

theorem gaussSlope_cont (b : ℝ) (X : Fin n → ℝ) : Continuous (gaussSlope b X) := by
  have := slopeKernel_cont b
  unfold gaussSlope; fun_prop

/-- The kernel estimate is a density in H¹(ℝ). -/
theorem gaussEst_lineH1 (hn : 0 < n) (hb : 0 < b) (X : Fin n → ℝ) : LineH1 (gaussEst b X) := by
  have hk := gaussKernel_integrable hb
  have hi (k : Fin n) : Integrable fun x => gaussKernel b (x - X k) := hk.comp_sub_right _
  have h2 (k : Fin n) : MemLp (fun x => gaussKernel b (x - X k)) 2 volume := by
    refine (memLp_two_iff_integrable_sq (hi k).aestronglyMeasurable).mpr ?_
    exact (gaussKernel_sq_integrable hb).comp_sub_right _
  have hd : deriv (gaussEst b X) = gaussSlope b X := funext fun x => (gaussEst_deriv b X x).deriv
  refine ⟨⟨fun x => ?_, ?_, ?_, ?_⟩, fun a c => ?_, ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun k _ => gaussKernel_nonneg hb.le _) (by positivity)
  · exact (integrable_finsetSum _ fun k _ => hi k).div_const _
  · unfold gaussEst
    rw [integral_div, integral_finsetSum _ fun k _ => hi k]
    simp_rw [integral_sub_right_eq_self (gaussKernel b), gauss_total hb]
    simp [hn.ne']
  · have h3 : MemLp (gaussEst b X) 2 volume := by
      have := (memLp_finsetSum Finset.univ fun k _ => h2 k).mul_const ((n:ℝ)⁻¹)
      exact this
    exact h3.integrable_sq
  · have hc : ContDiff ℝ 1 (gaussEst b X) := contDiff_one_iff_deriv.mpr
      ⟨fun x => (gaussEst_deriv b X x).differentiableAt, hd ▸ gaussSlope_cont b X⟩
    exact hc.contDiffOn.absolutelyContinuousOnInterval
  · rw [hd]; exact (gaussSlope_memLp hb X).integrable_sq

theorem kernel_mul (hc : 0 < c) (hu : MemLp u 2 volume) (x : ℝ) :
    Integrable fun y => gaussKernel c (x - y) * u y := by
  have h1 : MemLp (fun y => gaussKernel c (x - y)) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      ((gaussKernel_continuous c).comp (by fun_prop)).aestronglyMeasurable).mpr ?_
    exact (gaussKernel_sq_integrable hc).comp_sub_left x
  exact h1.integrable_mul hu

theorem smoothed_sub (hc : 0 < c) {v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    smoothed c (fun x => u x - v x) = fun x => smoothed c u x - smoothed c v x := by
  funext x
  simp only [smoothed, mul_sub]
  exact integral_sub (kernel_mul hc hu x) (kernel_mul hc hv x)

theorem smoothed_est (hb : 0 < b) (hc : 0 < c) (X : Fin n → ℝ) :
    smoothed c (gaussEst b X) = gaussEst √(b ^ 2 + c ^ 2) X := by
  funext x
  have h2 (k : Fin n) : MemLp (fun x => gaussKernel b (x - X k)) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      ((gaussKernel_continuous b).comp (by fun_prop)).aestronglyMeasurable).mpr ?_
    exact (gaussKernel_sq_integrable hb).comp_sub_right _
  simp only [smoothed, gaussEst, ← mul_div_assoc, Finset.mul_sum]
  rw [integral_div, integral_finsetSum _ fun k _ => kernel_mul hc (h2 k) x]
  simp_rw [gauss_conv hb hc]

theorem smoothed_slope_est (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) (X : Fin n → ℝ) :
    smoothed c (gaussSlope b X) = gaussSlope √(b ^ 2 + c ^ 2) X := by
  have h1 (b : ℝ) : deriv (gaussEst b X) = gaussSlope b X :=
    funext fun x => (gaussEst_deriv b X x).deriv
  rw [← h1, ← smoothed_deriv (gaussEst_lineH1 hn hb X) hc, smoothed_est hb hc, h1]

theorem smoothed_twice (h : LineH1 f) (hb : 0 < b) (hc : 0 < c) :
    smoothed c (smoothed b f) = smoothed √(b ^ 2 + c ^ 2) f := by
  funext x
  have hf := h.density.integrable
  have hi : Integrable (fun p : ℝ × ℝ => gaussKernel c (x - p.1) * (gaussKernel b (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ => gaussKernel b (p.1 - p.2) * f p.2)
        (volume.prod volume) := by
      have := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (gaussKernel_integrable hb)
      simpa only [ContinuousLinearMap.mul_apply', mul_comm] using this
    exact h1.bdd_mul (c := 1 / (c * √(2 * Real.pi)))
      ((gaussKernel_continuous c).comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (gaussKernel_nonneg hc.le _)]; exact gaussKernel_le hc.le _)
  simp only [smoothed, ← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [← mul_assoc]
  rw [integral_mul_const, gauss_conv hb hc]

theorem smoothed_slope_twice (h : LineH1 f) (hb : 0 < b) (hc : 0 < c) :
    smoothed c (smoothed b (deriv f)) = smoothed √(b ^ 2 + c ^ 2) (deriv f) := by
  rw [← smoothed_deriv h hb, ← smoothed_deriv (smoothed_lineH1 h hb) hc, smoothed_twice h hb hc,
    smoothed_deriv h (by positivity)]

/-- **The noise does not grow with the bandwidth.** -/
theorem band_noise_mono (h : LineH1 f) (hn : 0 < n) (hc : 0 < c) (hb : c ≤ b) (X : Fin n → ℝ) :
    ∫ x, (gaussSlope b X x - smoothed b (deriv f) x) ^ 2 ≤
      ∫ x, (gaussSlope c X x - smoothed c (deriv f) x) ^ 2 := by
  rcases hb.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hd : 0 < √(b ^ 2 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have e : √(c ^ 2 + √(b ^ 2 - c ^ 2) ^ 2) = b := by
    rw [Real.sq_sqrt (by nlinarith), add_sub_cancel, Real.sqrt_sq (by linarith)]
  have m1 := gaussSlope_memLp hc X
  have m2 := (smoothed_memLp hc (measurable_deriv f) (deriv_memLp h)).1
  have h1 := (smoothed_memLp hd ((gaussSlope_cont c X).measurable.sub
    (smoothed_slope_cont h hc).measurable) (m1.sub m2)).2
  have h2 := smoothed_sub hd m1 m2
  rw [smoothed_slope_est hn hc hd, smoothed_slope_twice h hc hd, e] at h2
  rw [show smoothed √(b ^ 2 - c ^ 2) (gaussSlope c X - smoothed c (deriv f)) = _ from h2] at h1
  exact h1

/-! ### All bandwidths at once -/

/-- The largest bias of the slope for bandwidths up to h. -/
def bandBias (v : ℝ → ℝ) (h : ℝ) : ℝ≥0∞ := ⨆ t ∈ Ioc 0 h, slopeBias v t

theorem bandBias_ne_top (hv : MemLp u 2 volume) (h : ℝ) : bandBias u h ≠ ∞ := by
  have h1 : bandBias u h ≤ (2 * ‖hv.toLp u‖ₑ) ^ 2 := by
    refine iSup₂_le fun t _ => ?_
    calc slopeBias u t ≤ ∫⁻ _, (2 * ‖hv.toLp u‖ₑ) ^ 2 ∂stdNormal :=
          lintegral_mono fun z => shiftSq_le hv _
      _ = _ := by simp [stdNormal]
  exact ne_top_of_le_ne_top (by finiteness) h1

theorem bandBias_tendsto (hm : Measurable u) (hv : MemLp u 2 volume) {H : ℕ → ℝ}
    (hH : Tendsto H atTop (𝓝 0)) :
    Tendsto (fun n => (bandBias u (H n)).toReal) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => bandBias u (H n)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp
      (ENNReal.tendsto_nhds_zero.mp (slopeBias_tendsto hm hv) ε hε)
    filter_upwards [hH.eventually_lt_const hδ] with n hn
    refine iSup₂_le fun t ht => h2 ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_lt hn
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h2
  exact h2

/-- **One bound for all bandwidths in [c,h].** -/
theorem slope_all (hf : LineH1 f) (hn : 0 < n) (hc : 0 < c) (hb : b ∈ Icc c h) (X : Fin n → ℝ) :
    ∫ x, (gaussSlope b X x - deriv f x) ^ 2 ≤
      3 * ((∫ x, (gaussSlope c X x - smoothed c (deriv f) x) ^ 2) +
        (bandBias (deriv f) h).toReal) := by
  have hb0 : 0 < b := hc.trans_le hb.1
  have hd := deriv_memLp hf
  have h1 := dist_three (gaussSlope_memLp hb0 X)
    (smoothed_memLp hb0 (measurable_deriv f) hd).1 hd hd
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
    add_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add (band_noise_mono hf hn hc hb.1 X)
    ((smoothed_slope_near hf hb0).trans ?_)) (by norm_num))
  exact ENNReal.toReal_mono (bandBias_ne_top hd h) (le_iSup₂ (f := fun t _ => slopeBias (deriv f) t)
    b ⟨hb0, hb.2⟩)

/-- **Any bandwidth in the window** gives the constant of the oracle, for every density in H¹(ℝ).
The bandwidth b n X may be chosen from the sample in any way. -/
theorem any_band_sharp {a : ℝ} (ha : 1 ≤ a) (hf : LineH1 f) {lo hi : ℕ → ℝ} (h0 : ∀ n, 0 < lo n)
    (h1 : Tendsto hi atTop (𝓝 0)) (h3 : Tendsto (fun n : ℕ => n * lo n ^ 3) atTop atTop)
    {b : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hb : ∀ n X, b n X ∈ Icc (lo n) (hi n))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => lineLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f),
      LineSlopeRat X (lineWidth a X (gaussSlope (b n X) X)) (gaussSlope (b n X) X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
        atTop (𝓝 (lineLimit f)) := by
  have := hf.density.prob
  have hprob (n : ℕ) : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by
    unfold sampleLaw; infer_instance
  have hN (n : ℕ) (hn : 0 < n) := slope_noise hf hn (h0 n)
  refine line_data_cap ha hf (s := fun n X => gaussSlope (b n X) X)
    (fun n X => gaussSlope_memLp ((h0 n).trans_le (hb n X).1) X)
    ((eventually_gt_atTop 0).mono fun n hn => ae_of_all _ fun X => slope_all hf hn (h0 n) (hb n X) X)
    ((eventually_gt_atTop 0).mono fun n hn =>
      ((hN n hn).1.add (integrable_const _)).const_mul 3) ?_ hτ hm hB
  have h4 := (((tendsto_const_nhds (x := slopeConst)).div_atTop h3).add
    (bandBias_tendsto (measurable_deriv f) (deriv_memLp hf) h1)).const_mul 3
  rw [add_zero, mul_zero] at h4
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun X =>
    mul_nonneg (by norm_num) (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      ENNReal.toReal_nonneg)) ?_ h4
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [integral_const_mul, integral_add (hN n hn).1 (integrable_const _), integral_const,
    probReal_univ, one_smul]
  linarith [(hN n hn).2]

end OracleCount.LineSlope
