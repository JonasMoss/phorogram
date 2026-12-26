module

public import PilotCv.Range
public import KernelSlope.Condition

/-! # The slope of the cross-validated pilot

`cv_slope_range` puts the range of `cv_range` and the bias of the slope together, for every density in
H¹[0,1]. For the uniform density the slope has no bias at any bandwidth, so there b₂ = 1 will do. So
condition (S) holds with no hypothesis on the bandwidth (`cv_condS`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PilotCv
open GeneralPilot FrequencyRule SlopeRule KernelSlope
variable {f : ℝ → ℝ} {b₁ b₂ : ℕ → ℝ} {J : ℕ → ℕ} {c : ℝ}

/-- The uniform density: the slope of the smoothed density is f' = 0 for every bandwidth. -/
theorem uniform_slope (hu : ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    ∀ᵐ x ∂unitVol, ∀ b, slopeSum (meanCoef f b) x - deriv f x = 0 := by
  have h1 (k : ℕ) (hk : 0 < k) : coef f k = 0 := by
    have e : coef f k = ∫ x in (0:ℝ)..1, cosB 0 x * cosB k x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx; simp only [hu x hx, cosB_zero]
    rw [e, cosB_ortho, ite_eq_right hk.ne]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume 1)]
    with x hx hne b
  have h2 : f =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hx.1 (hx.2.lt_of_ne hne)] with y hy
    exact hu y (Ioo_subset_Icc_self hy)
  have h3 : slopeSum (meanCoef f b) x = 0 := by
    have (k : ℕ) : -(Real.pi * k * meanCoef f b k) * sinB k x = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [meanCoef, h1 k hk]
    simp only [slopeSum, this, tsum_zero]
  rw [h3, h2.deriv_eq, deriv_const, sub_zero]

/-- **The range and the bias**, for every density in H¹[0,1]. All cross-validated bandwidths lie in
[b₁,b₂] with probability tending to one, n b₁³ → ∞, and the bias of the slope is at most r_n for all
b in the range at once, with r_n → 0 in L². -/
theorem cv_slope_range (h : H1Density f) : ∃ (b₁ b₂ : ℕ → ℝ) (r : ℕ → ℝ → ℝ),
    (∀ n, 0 < b₁ n) ∧ (∀ n, b₁ n ≤ b₂ n) ∧
    Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop ∧
    Tendsto (fun n => iidLaw (densLaw f) n {X | ∃ b, CvMin X b ∧ b ∉ Icc (b₁ n) (b₂ n)})
      atTop (𝓝 0) ∧
    (∀ n x, 0 ≤ r n x) ∧ (∀ n, MemLp (r n) 2 unitVol) ∧
    Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x ^ 2) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ᵐ x ∂unitVol, ∀ b, 0 < b → b ≤ b₂ n →
      |slopeSum (meanCoef f b) x - deriv f x| ≤ r n x := by
  by_cases hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1
  · obtain ⟨b₁, b₂, h1, h2, h3, h4, h5⟩ := cv_range h hne
    obtain ⟨r, r1, r2, r3, r4⟩ := bias_sup h h3
    exact ⟨b₁, b₂, r, h1, h2, h4, h5, r1, r2, r3, r4⟩
  · push Not at hne
    obtain ⟨b₁, h1, h2, h3, h4⟩ := cv_lower h
    refine ⟨b₁, fun _ => 1, fun _ _ => 0, h1, h2, h3, h4, fun _ _ => le_rfl,
      fun _ => MemLp.zero', by simp, Eventually.of_forall fun n => ?_⟩
    filter_upwards [uniform_slope hne] with x hx b _ _
    rw [hx b, abs_zero]

/-- The noise of the slope is small in blocks, for all bandwidths of the range at once. -/
theorem noise_small (h : H1Density f) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop) (hc : 0 < c)
    (hJ : ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(1/3:ℝ) ≤ J n) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => iidLaw (densLaw f) n
      {X | ENNReal.ofReal η < blockSq (J n) (noiseSup f (b₁ n) (b₂ n) X)}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (noiseC * (1 + 1 / (c ^ 2 * 1 ^ 2)) *
      (1 / (n * b₁ n ^ 3))) / ENNReal.ofReal η) atTop (𝓝 0) := by
    have h2 := (hnb.const_div_atTop 1).const_mul (noiseC * (1 + 1 / (c ^ 2 * 1 ^ 2)))
    simpa using ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal h2) (b := ENNReal.ofReal η)
      (.inr (ENNReal.ofReal_pos.2 hη).ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0, blocks_pos hc hJ, hJ, hnb.eventually_ge_atTop 1]
    with n hn hJ0 hJn hnn
  obtain ⟨W, w1, w2, w3⟩ := noiseSup_mean h hn (hb n) (hb' n) hJ0
  refine (measure_mono fun X hX => (le_of_lt hX).trans (w2 X)).trans
    ((meas_ge_le_lintegral_div w1.aemeasurable (ENNReal.ofReal_pos.2 hη).ne'
      ENNReal.ofReal_ne_top).trans ?_)
  gcongr
  exact w3.trans (ENNReal.ofReal_le_ofReal (rate_le hn (hb n) hc one_pos le_rfl hnn hJn))

/-- **Condition (S) for the cross-validated pilot**, for every density in H¹[0,1]. The function `bh`
is any minimizer of the criterion. -/
theorem cv_condS (h : H1Density f) (hc : 0 < c) (hJ : ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(1/3:ℝ) ≤ J n)
    {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hbh : ∀ n X, CvMin X (bh n X)) :
    ∃ r ν, CondS f (fun n X => kernelPilot (bh n X) X) J r ν := by
  classical
  obtain ⟨b₁, b₂, r, h1, h2, h3, h4, r1, r2, r3, r4⟩ := cv_slope_range h
  refine ⟨r, fun n X x => if bh n X ∈ Icc (b₁ n) (b₂ n) then noiseSup f (b₁ n) (b₂ n) X x else
    |deriv (fun y => kernelPilot (bh n X) X y - f y) x|,
    fun n X => kernelPilot_ac (hbh n X).pos X, r1, r2, r3, fun n X x => ?_, ?_, fun η hη => ?_⟩
  · split_ifs
    · exact noiseSup_nonneg (h2 n) X x
    · exact abs_nonneg _
  · filter_upwards [r4] with n hn X
    by_cases hX : bh n X ∈ Icc (b₁ n) (b₂ n)
    · simp only [hX, ite_true]
      filter_upwards [hn, error_deriv h (hbh n X).pos X] with x h5 h6
      rw [h6]
      exact slope_bound h (h1 n) hX X (h5 _ (hbh n X).pos hX.2)
    · simp only [hX, ite_false]
      exact ae_of_all _ fun x => le_add_of_nonneg_left (r1 n x)
  · have h5 := h4.add (noise_small h h1 h2 h3 hc hJ hη)
    rw [add_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
      fun n => (measure_mono ?_).trans (measure_union_le _ _)
    intro X hX
    by_cases hX' : bh n X ∈ Icc (b₁ n) (b₂ n)
    · right; simpa only [mem_ofPred_eq, hX', ite_true] using hX
    · exact Or.inl ⟨_, hbh n X, hX'⟩

/-- A property that fails rarely for every choice of a minimizer fails rarely for all minimizers at
once. The worst minimizer is a function of the sample. -/
theorem all_minimizers {Q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → Prop}
    (hQ : ∀ bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, CvMin X (bh n X)) →
      Tendsto (fun n => iidLaw (densLaw f) n {X | Q n X (bh n X)}) atTop (𝓝 0)) :
    Tendsto (fun n => iidLaw (densLaw f) n {X | ∃ b, CvMin X b ∧ Q n X b}) atTop (𝓝 0) := by
  classical
  choose b₀ _ hb₀ using exists_cvMin
  let bh (n : ℕ) (X : Fin n → ℝ) : ℝ :=
    if hX : ∃ b, CvMin X b ∧ Q n X b then hX.choose else b₀ n X
  have h1 (n X) : CvMin X (bh n X) := by
    simp only [bh]; split_ifs with hX
    · exact hX.choose_spec.1
    · exact hb₀ n X
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hQ bh h1)
    (fun _ => zero_le) fun n => measure_mono fun X hX => ?_
  have e : bh n X = Exists.choose hX := dite_eq_left hX
  simp only [mem_ofPred_eq, e]
  exact (Exists.choose_spec hX).2

end OracleCount.PilotCv
