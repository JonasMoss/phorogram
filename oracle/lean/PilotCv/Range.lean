module

public import PilotCv.Select

/-! # Cross-validation stays in the range

Proposition 5(b) of notes/one-rule.md, with probability tending to one in place of the rate. There is
a deterministic b₁ with n b₁³ → ∞ such that no minimizer of the criterion is below b₁
(`cv_lower`). If f is not uniform there is also b₂ → 0 such that none is above (`cv_range`).

The first part holds for the uniform density. The second cannot be proved this way there: the squared
bias is zero for every b, and b = 1 has the smallest risk. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PilotCv
open GeneralPilot KernelSlope
variable {f : ℝ → ℝ}

/-- If n^{2/3} μ_n → 0, a risk of at most μ_n forces b ≥ b₁ with n b₁³ → ∞. -/
theorem small_risk_lower (h : H1Density f) {μ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ μ n)
    (hμ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * μ n) atTop (𝓝 0)) :
    ∃ b₁ : ℕ → ℝ, (∀ n, 0 < b₁ n) ∧ (∀ n, b₁ n ≤ 1) ∧
      Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop ∧
      ∀ᶠ n in atTop, ∀ b, 0 < b → b ≤ 1 → risk f n b ≤ μ n → b₁ n ≤ b := by
  set G := ∫ x in (0:ℝ)..1, f x ^ 2 with hG
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hD (n : ℕ) : 1 ≤ n * μ n + G + 1 := by
    have := mul_nonneg n.cast_nonneg (h0 n); linarith
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun n => 1 / (8 * (n * μ n + G + 1)), fun n => ?_, fun n => ?_, ?_, ?_⟩
  · have := hD n; positivity
  · have := hD n
    rw [div_le_one (by positivity)]; linarith
  · have h1 : Tendsto (fun n : ℕ => 8 * ((n:ℝ)^(2/3:ℝ) * μ n + (G+1) / (n:ℝ)^(1/3:ℝ))) atTop
        (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (hμ.add (hT.const_div_atTop (G+1))).const_mul 8, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      have := h0 n
      simp only [mem_Ioi]; positivity
    refine ((tendsto_pow_atTop (n := 3) (by norm_num)).comp
      (tendsto_inv_nhdsGT_zero.comp h1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    set T := (n:ℝ)^(1/3:ℝ)
    have hT0 : 0 < T := by positivity
    have hT2 : (n:ℝ)^(2/3:ℝ) = T ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    have hT3 : (n:ℝ) = T ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    have hD' := hD n
    simp only [Function.comp_apply]
    have e : 8 * ((n:ℝ)^(2/3:ℝ) * μ n + (G+1) / T) = 8 * (n * μ n + G + 1) / T := by
      have e1 {N : ℝ} (hN : N = T ^ 3) :
          8 * (T ^ 2 * μ n + (G+1) / T) = 8 * (N * μ n + G + 1) / T := by rw [hN]; field_simp; ring
      rw [hT2]; exact e1 hT3
    rw [e, inv_div, div_pow, div_pow, ← hT3]; ring
  · filter_upwards [eventually_gt_atTop 0] with n hn b hb hb1 hr
    have h1 := risk_ge_inv h hn hb hb1
    have h2 : (n:ℝ) * risk f n b ≤ n * μ n := by gcongr
    have h3 := hD n
    rw [div_le_iff₀ (by positivity)]
    have h4 : 1 / (8 * b) ≤ n * μ n + G + 1 := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    linarith

/-- If f is not uniform and μ_n → 0, a risk of at most μ_n forces b ≤ (μ_n/κ)^{1/4}. -/
theorem small_risk_upper (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {μ : ℕ → ℝ}
    (hμ : Tendsto μ atTop (𝓝 0)) : ∃ b₂ : ℕ → ℝ, Tendsto b₂ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ b, 0 < b → b ≤ 1 → risk f n b ≤ μ n → b ≤ b₂ n := by
  obtain ⟨κ, hκ, hr⟩ := risk_ge_pow h hne
  refine ⟨fun n => √(√(μ n / κ)), ?_, ?_⟩
  · have hc : Continuous fun x : ℝ => √(√(x / κ)) := by fun_prop
    have := (hc.tendsto 0).comp hμ
    simp only [zero_div, Real.sqrt_zero] at this
    exact this
  · filter_upwards [eventually_gt_atTop 0] with n hn b hb hb1 h1
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    rw [le_div_iff₀ hκ]
    have := hr n hn b hb hb1
    linarith [show (b ^ 2) ^ 2 * κ = κ * b ^ 4 by ring]

theorem mu_small {μ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ μ n)
    (hμ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * μ n) atTop (𝓝 0)) : Tendsto μ atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall h0) ?_ hμ
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact le_mul_of_one_le_left (h0 n) (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

/-- **The lower end, for every density in H¹[0,1].** With probability tending to one no minimizer of
the criterion is below b₁, and n b₁³ → ∞. -/
theorem cv_lower (h : H1Density f) : ∃ b₁ : ℕ → ℝ, (∀ n, 0 < b₁ n) ∧ (∀ n, b₁ n ≤ 1) ∧
    Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop ∧
    Tendsto (fun n => iidLaw (densLaw f) n {X | ∃ b, CvMin X b ∧ b ∉ Icc (b₁ n) 1})
      atTop (𝓝 0) := by
  obtain ⟨μ, m0, m1, m2⟩ := cv_size h
  obtain ⟨b₁, h1, h2, h3, h4⟩ := small_risk_lower h m0 m1
  refine ⟨b₁, h1, h2, h3, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds m2
    (Eventually.of_forall fun _ => zero_le) (h4.mono fun n hn => measure_mono ?_)⟩
  rintro X ⟨b, hb, hX⟩
  refine ⟨b, hb, not_le.1 fun h5 => hX ⟨hn b hb.pos hb.le_one ?_, hb.le_one⟩⟩
  linarith [sqDist_nonneg (kernelPilot b X) f]

/-- **Proposition 5(b), in probability.** If f is not uniform there are deterministic b₁ ≤ b₂ with
b₂ → 0 and n b₁³ → ∞ such that, with probability tending to one, all bandwidths that minimize the
criterion lie in [b₁,b₂]. -/
theorem cv_range (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : ∃ b₁ b₂ : ℕ → ℝ,
    (∀ n, 0 < b₁ n) ∧ (∀ n, b₁ n ≤ b₂ n) ∧ Tendsto b₂ atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop ∧
    Tendsto (fun n => iidLaw (densLaw f) n {X | ∃ b, CvMin X b ∧ b ∉ Icc (b₁ n) (b₂ n)})
      atTop (𝓝 0) := by
  have := h.prob
  obtain ⟨μ, m0, m1, m2⟩ := cv_size h
  obtain ⟨b₁, h1, _, h3, h4⟩ := small_risk_lower h m0 m1
  obtain ⟨β, h5, h6⟩ := small_risk_upper h hne (mu_small m0 m1)
  -- some sample is not exceptional, and its minimizer lies between b₁ and β
  have h7 : ∀ᶠ n in atTop, b₁ n ≤ β n := by
    filter_upwards [h4, h6, m2.eventually_lt_const zero_lt_one] with n k1 k2 k3
    obtain ⟨bh, _, hbh⟩ := exists_cvMin n
    obtain ⟨X, hX⟩ : ∃ X : Fin n → ℝ, X ∉ {X | ∃ b, CvMin X b ∧
        μ n < sqDist (kernelPilot b X) f + risk f n b} := by
      by_contra! hall
      rw [eq_univ_of_forall hall, measure_univ] at k3
      exact lt_irrefl _ k3
    have hr : risk f n (bh X) ≤ μ n := by
      by_contra! hlt
      exact hX ⟨_, hbh X, by linarith [sqDist_nonneg (kernelPilot (bh X) X) f]⟩
    exact (k1 _ (hbh X).pos (hbh X).le_one hr).trans (k2 _ (hbh X).pos (hbh X).le_one hr)
  refine ⟨b₁, fun n => max (b₁ n) (β n), h1, fun n => le_max_left _ _,
    h5.congr' (h7.mono fun n hn => (max_eq_right hn).symm), h3,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds m2
      (Eventually.of_forall fun _ => zero_le) ?_⟩
  filter_upwards [h4, h6] with n k1 k2
  refine measure_mono ?_
  rintro X ⟨b, hb, hX⟩
  refine ⟨b, hb, not_le.1 fun h8 => ?_⟩
  have hr : risk f n b ≤ μ n := by linarith [sqDist_nonneg (kernelPilot b X) f]
  exact hX ⟨k1 b hb.pos hb.le_one hr, (k2 b hb.pos hb.le_one hr).trans (le_max_right _ _)⟩

end OracleCount.PilotCv
