module

public import RegularSecond.Maxima.Interface

/-! # Gaussian enlargement of sets

The rotation argument of Maurey and Pisier: along $w_\theta=\cos\theta\,w+\sin\theta\,w'$ the
derivative is independent of the position. It gives $P(d(w,S)\ge r)P(S)\le e^{-r^2/5}$. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Maxima

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Laplace transform of a linear functional. -/
theorem lintegral_exp_dual (L : StrongDual ℝ E) (hL : ‖L‖ ≤ 1) (c : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (c * L y)) ∂stdGaussian E ≤ ENNReal.ofReal (exp (c ^ 2 / 2)) := by
  have hm : (stdGaussian E).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have e : ∫⁻ y, ENNReal.ofReal (exp (c * L y)) ∂stdGaussian E =
      ∫⁻ x, ENNReal.ofReal (exp (c * x)) ∂gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [← hm, lintegral_map (by fun_prop) (by fun_prop)]
  rw [e, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal c)
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal)) c
  simp only [mgf, id] at this
  rw [this, exp_le_exp, Real.coe_toNNReal _ (sq_nonneg _)]
  have h1 : ‖L‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
  nlinarith [sq_nonneg c]

/-- The uniform law of the angle. -/
def angleLaw : Measure ℝ := ENNReal.ofReal (2 / π) • volume.restrict (Ioc 0 (π / 2))

instance : IsProbabilityMeasure angleLaw := by
  refine ⟨?_⟩
  rw [angleLaw, smul_apply, Measure.restrict_apply_univ, volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  have := pi_pos.ne'
  rw [show 2 / π * (π / 2 - 0) = 1 by field_simp; simp, ENNReal.ofReal_one]

theorem integrable_angle {f : ℝ → ℝ} (hf : Continuous f) : Integrable f angleLaw :=
  ((hf.integrableOn_Icc (a := 0) (b := π / 2)).mono_set Ioc_subset_Icc_self).smul_measure
    ENNReal.ofReal_ne_top

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem angle_step {G : E → ℝ} (hG : ContDiff ℝ 1 G) (t : ℝ) (p : E × E) :
    ENNReal.ofReal (exp (t * (G p.2 - G p.1))) ≤ ∫⁻ θ, ENNReal.ofReal
      (exp (t * (π / 2) * fderiv ℝ G (ContinuousLinearMap.rotation θ p).1
        (ContinuousLinearMap.rotation θ p).2)) ∂angleLaw := by
  simp only [ContinuousLinearMap.rotation_apply]
  set h : ℝ → ℝ := fun θ => fderiv ℝ G (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2)
  have hc : Continuous h := by
    have := hG.continuous_fderiv one_ne_zero
    fun_prop
  have hd (θ : ℝ) : HasDerivAt (fun θ => G (cos θ • p.1 + sin θ • p.2)) (h θ) θ := by
    have h1 : HasDerivAt (fun θ => cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2) θ :=
      ((hasDerivAt_cos θ).smul_const _).add ((hasDerivAt_sin θ).smul_const _)
    exact ((hG.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt θ h1
  have hi : ∫ θ in (0:ℝ)..π / 2, h θ = G p.2 - G p.1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (hc.intervalIntegrable _ _)]
    simp
  have he : ∫ θ, t * (π / 2) * h θ ∂angleLaw = t * (G p.2 - G p.1) := by
    rw [integral_const_mul, angleLaw, integral_smul_measure, ← hi,
      intervalIntegral.integral_of_le (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have := pi_pos.ne'
    rw [smul_eq_mul]
    field_simp
  rw [← he]
  have hc' : Continuous fun θ => t * (π / 2) * h θ := by fun_prop
  have hj := convexOn_exp.map_integral_le (μ := angleLaw) continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) (integrable_angle hc')
    (integrable_angle (continuous_exp.comp hc'))
  refine (ENNReal.ofReal_le_ofReal hj).trans (le_of_eq ?_)
  exact ofReal_integral_eq_lintegral_ofReal (integrable_angle (continuous_exp.comp hc'))
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)

/-- Maurey and Pisier. -/
theorem maurey_pisier {G : E → ℝ} (hG : ContDiff ℝ 1 G) (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ 1) (t : ℝ) :
    ∫⁻ p, ENNReal.ofReal (exp (t * (G p.2 - G p.1))) ∂(stdGaussian E).prod (stdGaussian E) ≤
      ENNReal.ofReal (exp (π ^ 2 * t ^ 2 / 8)) := by
  have hf := hG.continuous_fderiv one_ne_zero
  have hF : Continuous fun p : E × E =>
      ENNReal.ofReal (exp (t * (π / 2) * fderiv ℝ G p.1 p.2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hR : Continuous fun q : (E × E) × ℝ => ENNReal.ofReal
      (exp (t * (π / 2) * fderiv ℝ G (ContinuousLinearMap.rotation q.2 q.1).1
        (ContinuousLinearMap.rotation q.2 q.1).2)) := by
    simp only [ContinuousLinearMap.rotation_apply]
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  refine (lintegral_mono fun p => angle_step hG t p).trans ?_
  rw [lintegral_lintegral_swap hR.measurable.aemeasurable]
  have hθ (θ : ℝ) : ∫⁻ p, ENNReal.ofReal
      (exp (t * (π / 2) * fderiv ℝ G (ContinuousLinearMap.rotation θ p).1
        (ContinuousLinearMap.rotation θ p).2)) ∂(stdGaussian E).prod (stdGaussian E) ≤
      ENNReal.ofReal (exp (π ^ 2 * t ^ 2 / 8)) := by
    have hr := IsGaussian.map_rotation_eq_self (μ := stdGaussian E)
      (by simp only [id]; exact integral_id_stdGaussian) θ
    rw [← lintegral_map (f := fun p : E × E =>
      ENNReal.ofReal (exp (t * (π / 2) * fderiv ℝ G p.1 p.2))) hF.measurable (by fun_prop), hr,
      lintegral_prod _ hF.measurable.aemeasurable]
    refine (lintegral_mono fun x => lintegral_exp_dual _ (hL x) _).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_of_eq (by ring)))
  refine (lintegral_mono hθ).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- A Lipschitz function is close to a smooth one with the same constant. -/
theorem exists_smooth {G : E → ℝ} (hG : LipschitzWith 1 G) {η : ℝ} (hη : 0 < η) :
    ∃ H : E → ℝ, ContDiff ℝ 1 H ∧ (∀ x, ‖fderiv ℝ H x‖ ≤ 1) ∧ ∀ x, |H x - G x| ≤ η := by
  let φ : ContDiffBump (0 : E) := ⟨η / 2, η, by positivity, by linarith⟩
  let H : E → ℝ := convolution (φ.normed volume) G
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) volume
  have hi (x : E) : Integrable (fun z => φ.normed volume z * G (x - z)) :=
    (φ.continuous_normed.mul (hG.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have hH (x : E) : H x = ∫ z, φ.normed volume z * G (x - z) := rfl
  have hl : LipschitzWith 1 H := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, hH, hH, ← integral_sub (hi x) (hi y), NNReal.coe_one, one_mul,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun z => φ.normed volume z * dist x y)
      (φ.integrable_normed.mul_const _) (Filter.Eventually.of_forall fun z => ?_)).trans ?_
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed z)]
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed z)
      have := hG.dist_le_mul (x - z) (y - z)
      simpa [Real.dist_eq] using this
    · rw [integral_mul_const, φ.integral_normed, one_mul]
  refine ⟨H, ?_, fun x => by simpa using norm_fderiv_le_of_lipschitz ℝ hl (x₀ := x), fun x => ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hG.continuous.locallyIntegrable
  · rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hG.continuous.aestronglyMeasurable fun y hy => ?_
    have := hG.dist_le_mul y x
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans (Metric.mem_ball.1 hy).le

/-- **Enlargement.** Few points are far from a set of positive probability. -/
theorem enlarge (S : Set E) (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r) :
    (stdGaussian E).real {w | ∀ a ∈ S, r ≤ ‖w - a‖} * (stdGaussian E).real S ≤
      exp (-(r ^ 2 / 5)) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using (exp_pos _).le
  set B : Set E := {w | r ≤ Metric.infDist w S}
  have hB : MeasurableSet B := measurableSet_le measurable_const (Metric.continuous_infDist_pt S).measurable
  have hsub : {w | ∀ a ∈ S, r ≤ ‖w - a‖} ⊆ B := fun w hw => by
    refine (Metric.le_infDist hne).2 fun a ha => ?_
    rw [dist_eq_norm]; exact hw a ha
  refine (mul_le_mul_of_nonneg_right (measureReal_mono hsub) measureReal_nonneg).trans ?_
  obtain ⟨H, h1, h2, h3⟩ := exists_smooth (Metric.lipschitz_infDist_pt S)
    (η := 3 / 1000 * r) (by positivity)
  set t := 2 * r / 5
  have h := maurey_pisier h1 h2 t
  have hlow : ENNReal.ofReal (exp (t * (r - 6 / 1000 * r))) *
      (stdGaussian E S * stdGaussian E B) ≤
      ∫⁻ p, ENNReal.ofReal (exp (t * (H p.2 - H p.1))) ∂(stdGaussian E).prod (stdGaussian E) := by
    rw [← Measure.prod_prod, ← setLIntegral_const]
    refine (setLIntegral_mono' (hS.prod hB) fun p hp => ?_).trans (setLIntegral_le_lintegral _ _)
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have a1 := abs_le.1 (h3 p.1)
    have a2 := abs_le.1 (h3 p.2)
    have a3 : Metric.infDist p.1 S = 0 := Metric.infDist_zero_of_mem hp.1
    have a4 : r ≤ Metric.infDist p.2 S := hp.2
    linarith [a1.2, a2.1]
  have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlow.trans h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (exp_pos _).le] at h5
  change _ * ((stdGaussian E).real S * (stdGaussian E).real B) ≤ _ at h5
  have h6 : exp (π ^ 2 * t ^ 2 / 8) ≤ exp (t * (r - 6 / 1000 * r)) * exp (-(r ^ 2 / 5)) := by
    rw [← exp_add, exp_le_exp]
    have hp : π ^ 2 ≤ 9.87 := by nlinarith [pi_lt_d4, pi_pos]
    have : π ^ 2 * t ^ 2 ≤ 9.87 * t ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg t)
    simp only [t] at this ⊢
    nlinarith [sq_nonneg r]
  rw [mul_comm]
  exact le_of_mul_le_mul_left (h5.trans h6) (exp_pos _)

end OracleCount.RegularSecond.Maxima
