module

public import SlopeRule.Main
public import GeneralPilot.Spline

/-! # A pilot with a consistent slope

The least squares linear spline with J n cells has a consistent slope for every density in H¹[0,1]
if J n → ∞ and (J n)³/n → 0 (`spline_slope`). So `slope_sharp` applies to it (`spline_sharp`). Its
own risk may be of larger order than that of the oracle: J n can grow as slowly as one likes. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f : ℝ → ℝ} {n J : ℕ}

/-- The slope of the least squares linear spline with J cells. -/
def splineSlope {n : ℕ} (J : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := deriv (linPilot (hatKernel J) X)

theorem hatSum_slope_memLp (J : ℕ) (c : ℕ → ℝ) : MemLp (deriv (hatSum J c)) 2 unitVol := by
  obtain ⟨K, hK⟩ := hatSum_lipschitz J c
  exact MemLp.of_bound (measurable_deriv _).aestronglyMeasurable K
    (ae_of_all _ fun x => norm_deriv_le_of_lipschitz hK)

theorem splineSlope_memLp (J : ℕ) (X : Fin n → ℝ) : MemLp (splineSlope J X) 2 unitVol := by
  obtain ⟨c, hc⟩ := linPilot_hat J X
  rw [splineSlope, hc]; exact hatSum_slope_memLp J c

/-- The slope error of a spline, by its error and the errors of the interpolant. -/
theorem hatSum_slope_le (h : H1Density f) (hJ : 0 < J) (c : ℕ → ℝ) :
    sqDist (deriv (hatSum J c)) (deriv f) ≤ 2 * sqDist (deriv (nodal J f)) (deriv f) +
      48 * J ^ 2 * (sqDist (hatSum J c) f + sqDist (nodal J f) f) := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hd := deriv_memLp h
  have i1 : Integrable (fun x => (deriv (hatSum J c) x - deriv f x) ^ 2) unitVol :=
    ((hatSum_slope_memLp J c).sub hd).integrable_sq
  have i2 : Integrable (fun x => (deriv (nodal J f) x - deriv f x) ^ 2) unitVol :=
    ((hatSum_slope_memLp J _).sub hd).integrable_sq
  have i3 := windowSq_integrable J 0 (diffCoef J f c)
  have k1 : ∫ x, (deriv (hatSum J c) x - deriv f x) ^ 2 ∂unitVol ≤
      ∫ x, (2 * (deriv (nodal J f) x - deriv f x) ^ 2 +
        2 * windowSq J 0 (diffCoef J f c) x) ∂unitVol := by
    refine integral_mono_ae i1 ((i2.const_mul 2).add (i3.const_mul 2)) ?_
    filter_upwards [slope_split hJ f c, ae_restrict_mem measurableSet_Ioc] with x h1 hx
    have h2 := slope_sq_le_window (d := 0) hJ (diffCoef J f c) (x := x) (Ioc_subset_Icc_self hx)
      (by simp)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h3
    set a := |deriv (nodal J f) x - deriv f x| with ha
    set b := |cellSlope J (diffCoef J f c) (meshTag J x)| with hb
    have h4 : a ^ 2 = (deriv (nodal J f) x - deriv f x) ^ 2 := sq_abs _
    have h5 : b ^ 2 = cellSlope J (diffCoef J f c) (meshTag J x) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (a - b)]
  rw [integral_add (i2.const_mul 2) (i3.const_mul 2), integral_const_mul, integral_const_mul] at k1
  have k2 := windowSq_integral_le hJ le_rfl (diffCoef J f c)
  have hc : ContinuousOn f (Icc 0 1) := by simpa using h.ac.continuousOn
  have k3 := mul_le_mul_of_nonneg_left (diff_sq_le hc J c) (by positivity : (0:ℝ) ≤ 12 * J ^ 2)
  have e1 (I : ℝ) : (1 / (J:ℝ) + 2 * 0) * (12 * (J:ℝ) ^ 3 * I) = 12 * J ^ 2 * I := by
    field_simp; ring
  rw [e1] at k2
  rw [← unit_int, ← unit_int] at k1
  simp only [sqDist] at k3 ⊢
  linarith

/-- **The slope of the spline is consistent**: a bound for the squared error with mean tending to
zero. -/
theorem spline_slope (h : H1Density f) {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (hJn : Tendsto (fun n : ℕ => (J n:ℝ) ^ 3 / n) atTop (𝓝 0)) :
    ∃ E : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, ∀ X, sqDist (splineSlope (J n) X) (deriv f) ≤ E n X) ∧
      (∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n)) ∧
      Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0) := by
  have hp := sampleLaw_prob h
  let a (n : ℕ) : ℝ := 2 * sqDist (deriv (nodal (J n) f)) (deriv f) +
    48 * J n ^ 2 * sqDist (nodal (J n) f) f
  let E (n : ℕ) (X : Fin n → ℝ) : ℝ :=
    48 * J n ^ 2 * sqDist (linPilot (hatKernel (J n)) X) f + a n
  have hr {n : ℕ} (hn : 1 ≤ n) (hj : 0 < J n) :
      Integrable (fun X => sqDist (linPilot (hatKernel (J n)) X) f) (sampleLaw f n) :=
    (linPilot_risk_le h (hatKernel_good' hj) hn).1
  have l1 := (slope_tendsto h.ac h.sq).comp hJ
  have l2 := (nodal_error h.ac h.sq).comp hJ
  refine ⟨E, ?_, ?_, ?_⟩
  · filter_upwards [hJ.eventually_gt_atTop 0] with n hj X
    obtain ⟨c, hc⟩ := linPilot_hat (J n) X
    have k := hatSum_slope_le h hj c
    simp only [E, a, splineSlope]
    rw [hc]; linarith
  · filter_upwards [hJ.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hj hn
    exact ((hr hn hj).const_mul _).add (integrable_const _)
  · have l3 : Tendsto (fun n : ℕ => 2 * sqDist (deriv (nodal (J n) f)) (deriv f) +
        96 * ((J n:ℝ) ^ 2 * sqDist (nodal (J n) f) f) + 192 * ((J n:ℝ) ^ 3 / n)) atTop (𝓝 0) := by
      have := ((l1.const_mul 2).add (l2.const_mul 96)).add (hJn.const_mul 192)
      simpa [Function.comp_def, sqDist] using this
    refine squeeze_zero' ?_ ?_ l3
    · refine Eventually.of_forall fun n => integral_nonneg fun X => ?_
      have h1 := sqDist_nonneg (linPilot (hatKernel (J n)) X) f
      have h2 := sqDist_nonneg (deriv (nodal (J n) f)) (deriv f)
      have h3 := sqDist_nonneg (nodal (J n) f) f
      simp only [E, a, Pi.zero_apply]
      positivity
    · filter_upwards [hJ.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hj hn
      have e : ∫ X, E n X ∂sampleLaw f n = 48 * J n ^ 2 *
          (∫ X, sqDist (linPilot (hatKernel (J n)) X) f ∂sampleLaw f n) + a n := by
        have := integral_add ((hr hn hj).const_mul (48 * (J n:ℝ) ^ 2))
          (integrable_const (μ := sampleLaw f n) (a n))
        simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at this
        exact this
      have k := mul_le_mul_of_nonneg_left (cand_risk h hn hj)
        (by positivity : (0:ℝ) ≤ 48 * J n ^ 2)
      have e2 : 48 * (J n:ℝ) ^ 2 * (sqDist (nodal (J n) f) f + 4 * J n / n) =
          48 * ((J n:ℝ) ^ 2 * sqDist (nodal (J n) f) f) + 192 * ((J n:ℝ) ^ 3 / n) := by ring
      rw [e2] at k
      rw [e]; simp only [a]; linarith

/-- **A pilot of any slower rate.** The histogram search with the slope of a least squares spline
with J n → ∞ cells, (J n)³/n → 0, and bins of length at most β n^{-1/3}. -/
theorem spline_sharp (h : H1Density f) {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (hJn : Tendsto (fun n : ℕ => (J n:ℝ) ^ 3 / n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n, Measurable fun X => histLoss f X (B n X)) →
      (∀ᶠ n in atTop, ∀ X, SlopeFit X (β / cbrt n) (splineSlope (J n) X) (τ n) (B n X)) →
      ∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n - limitRisk f| ≤ η := by
  obtain ⟨E, e1, e2, e3⟩ := spline_slope h hJ hJn
  exact slope_sharp h (fun n X => splineSlope_memLp (J n) X) e1 e2 e3 hτ hη

/-- **The exact limit from a pilot of any slower rate.** For each density some growing bounds on the
bins give the oracle's constant. How fast they may grow depends on the density. -/
theorem spline_sharp_grow (h : H1Density f) {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (hJn : Tendsto (fun n : ℕ => (J n:ℝ) ^ 3 / n) atTop (𝓝 0)) :
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧
      ∀ τ : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) →
      ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n, Measurable fun X => histLoss f X (B n X)) →
      (∀ᶠ n in atTop, ∀ X, SlopeFit X (β n / cbrt n) (splineSlope (J n) X) (τ n) (B n X)) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (limitRisk f)) := by
  obtain ⟨E, e1, e2, e3⟩ := spline_slope h hJ hJn
  obtain ⟨β, b1, b2⟩ := exists_grow e3 (e1.mono fun n hn =>
    integral_nonneg fun X => (sqDist_nonneg _ _).trans (hn X))
  exact ⟨β, b1, fun τ hτ B hm hB =>
    (slope_sharp_grow h (fun n X => splineSlope_memLp (J n) X) e1 e2 hτ b1 b2 hm hB).2⟩

end OracleCount.SlopeRule
