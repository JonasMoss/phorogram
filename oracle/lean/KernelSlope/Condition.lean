module

public import KernelSlope.Family
public import KernelSlope.Maximal
public import KernelSlope.Main

/-! # Corollary 3 of notes/grid-pilots.md

The kernel estimate satisfies condition (S), with a bandwidth that may be chosen from the sample in any way inside
a range [b₁,b₂] with b₂ → 0 and n b₁³ → ∞ (`kernel_condS_data`). It may leave the range with a probability
that tends to zero. A deterministic bandwidth is the case b₁ = b₂ (`kernel_condS`).

`kernel_variation_all`: the total variation of g_b - f is small for all b in the range at once.
`kernel_tight`: if n b₁³ is only bounded below, the two parts of the error are bounded. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule
variable {f : ℝ → ℝ} {b b₁ b₂ : ℕ → ℝ} {J : ℕ → ℕ} {c : ℝ}

theorem noiseC_pos : 0 < noiseC := by
  unfold noiseC; linarith [powC_pos 1, powC_pos 2, powC_pos 3, powC_pos 4]

/-- With blocks of length at most 1/(c n^{1/3}) the second term of `noiseSup_mean` is dominated by the
first. -/
theorem rate_le {n J : ℕ} {a b : ℝ} (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (ha1 : a ≤ 1)
    (hab : a ≤ n * b ^ 3) (hJ : c * (n:ℝ)^(1/3:ℝ) ≤ J) :
    noiseC * (1 / (n * b ^ 3) + 1 / (J ^ 2 * n * b ^ 5)) ≤
      noiseC * (1 + 1 / (c ^ 2 * a ^ 2)) * (1 / (n * b ^ 3)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hC := noiseC_pos
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT0 : 0 < T := by positivity
  have hT3 : T ^ 3 = n := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have h1 : a ≤ T * b := by
    by_contra! h
    have h2 : 0 < T * b := by positivity
    have h3 : (T * b) ^ 3 ≤ T * b := by
      have h5 : (T * b) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    rw [mul_pow, hT3] at h3
    linarith
  have h4 : c ^ 2 * a ^ 2 * (n * b ^ 3) ≤ J ^ 2 * n * b ^ 5 := by
    have h5 : c ^ 2 * T ^ 2 ≤ (J:ℝ) ^ 2 := by rw [← mul_pow]; gcongr
    have h6 : a ^ 2 ≤ (T * b) ^ 2 := by gcongr
    calc c ^ 2 * a ^ 2 * (n * b ^ 3) ≤ c ^ 2 * (T * b) ^ 2 * (n * b ^ 3) := by gcongr
      _ = c ^ 2 * T ^ 2 * (n * b ^ 5) := by ring
      _ ≤ (J:ℝ) ^ 2 * (n * b ^ 5) := by gcongr
      _ = _ := by ring
  have h7 : 1 / (J ^ 2 * n * b ^ 5) ≤ 1 / (c ^ 2 * a ^ 2) * (1 / (n * b ^ 3)) := by
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) h4
  rw [mul_assoc noiseC (1 + _)]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [add_mul, one_mul]; linarith

/-- The error of the slope is at most the bias plus `noiseSup`, for every bandwidth in the range. -/
theorem slope_bound (h : H1Density f) {n : ℕ} {l u b ρ x : ℝ} (hl : 0 < l) (hb : b ∈ Icc l u)
    (X : Fin n → ℝ) (hρ : |slopeSum (meanCoef f b) x - deriv f x| ≤ ρ) :
    |deriv (kernelPilot b X) x - deriv f x| ≤ ρ + noiseSup f l u X x := by
  rw [slope_split h (hl.trans_le hb.1),
    show slopeSum (meanCoef f b) x + slopeSum (noiseCoef f b X) x - deriv f x =
      (slopeSum (meanCoef f b) x - deriv f x) + slopeSum (noiseCoef f b X) x by ring]
  exact (abs_add_le _ _).trans (add_le_add hρ (noise_le_sup h hl hb.1 hb.2 X x))

theorem error_deriv (h : H1Density f) {n : ℕ} {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ) :
    ∀ᵐ x ∂unitVol, deriv (fun y => kernelPilot b X y - f y) x =
      deriv (kernelPilot b X) x - deriv f x := by
  filter_upwards [ae_restrict_of_ae h.ac.ae_differentiableAt, ae_restrict_mem measurableSet_Ioc]
    with x h1 hx
  refine deriv_fun_sub ((kernelPilot_contDiff hb X).differentiable one_ne_zero x) (h1 ?_)
  rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx

theorem blocks_pos (hc : 0 < c) (hJ : ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(1/3:ℝ) ≤ J n) :
    ∀ᶠ n in atTop, 0 < J n := by
  filter_upwards [hJ, eventually_gt_atTop 0] with n h1 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact_mod_cast (show 0 < c * (n:ℝ)^(1/3:ℝ) by positivity).trans_le h1

/-- **Corollary 3, with a bandwidth from the data.** The bandwidth `bh` is any function of the sample.
It lies in [b₁,b₂] up to a probability that tends to zero. If b₂ → 0 and n b₁³ → ∞ the kernel
estimate satisfies condition (S), for any numbers J_n ≥ c n^{1/3} of blocks. -/
theorem kernel_condS_data (h : H1Density f) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hb0 : Tendsto b₂ atTop (𝓝 0)) (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop)
    (hc : 0 < c) (hJ : ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(1/3:ℝ) ≤ J n)
    {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hbh : ∀ n X, 0 < bh n X)
    (hr : Tendsto (fun n => sampleLaw f n {X | bh n X ∉ Icc (b₁ n) (b₂ n)}) atTop (𝓝 0)) :
    ∃ r ν, CondS f (fun n X => kernelPilot (bh n X) X) J r ν := by
  classical
  obtain ⟨r, r1, r2, r3, r4⟩ := bias_sup h hb0
  refine ⟨r, fun n X x => if bh n X ∈ Icc (b₁ n) (b₂ n) then noiseSup f (b₁ n) (b₂ n) X x else
    |deriv (fun y => kernelPilot (bh n X) X y - f y) x|,
    fun n X => kernelPilot_ac (hbh n X) X, r1, r2, r3, fun n X x => ?_, ?_, fun η hη => ?_⟩
  · split_ifs
    · exact noiseSup_nonneg (hb' n) X x
    · exact abs_nonneg _
  · filter_upwards [r4] with n hn X
    by_cases hX : bh n X ∈ Icc (b₁ n) (b₂ n)
    · simp only [hX, ite_true]
      filter_upwards [hn, error_deriv h (hbh n X) X] with x h1 h2
      rw [h2]
      exact slope_bound h (hb n) hX X (h1 _ (hbh n X) hX.2)
    · simp only [hX, ite_false]
      exact ae_of_all _ fun x => le_add_of_nonneg_left (r1 n x)
  · have h1 : Tendsto (fun n => sampleLaw f n {X | bh n X ∉ Icc (b₁ n) (b₂ n)} +
        ENNReal.ofReal (noiseC * (1 + 1 / (c ^ 2 * 1 ^ 2)) * (1 / (n * b₁ n ^ 3))) / ENNReal.ofReal η)
        atTop (𝓝 0) := by
      have h2 := (hnb.const_div_atTop 1).const_mul (noiseC * (1 + 1 / (c ^ 2 * 1 ^ 2)))
      have h3 := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal h2) (b := ENNReal.ofReal η)
        (.inr (ENNReal.ofReal_pos.2 hη).ne')
      simpa using hr.add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0, blocks_pos hc hJ, hJ, hnb.eventually_ge_atTop 1]
      with n hn hJ0 hJn hnn
    obtain ⟨W, w1, w2, w3⟩ := noiseSup_mean h hn (hb n) (hb' n) hJ0
    have h2 : {X | ENNReal.ofReal η < blockSq (J n) (fun x => if bh n X ∈ Icc (b₁ n) (b₂ n) then
        noiseSup f (b₁ n) (b₂ n) X x else |deriv (fun y => kernelPilot (bh n X) X y - f y) x|)} ⊆
        {X | bh n X ∉ Icc (b₁ n) (b₂ n)} ∪ {X | ENNReal.ofReal η ≤ W X} := by
      intro X hX
      by_cases hX' : bh n X ∈ Icc (b₁ n) (b₂ n)
      · right
        simp only [mem_ofPred_eq, hX', ite_true] at hX
        exact hX.le.trans (w2 X)
      · exact Or.inl hX'
    refine (measure_mono h2).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    refine (meas_ge_le_lintegral_div w1.aemeasurable (ENNReal.ofReal_pos.2 hη).ne'
      ENNReal.ofReal_ne_top).trans ?_
    gcongr
    exact w3.trans (ENNReal.ofReal_le_ofReal
      (rate_le hn (hb n) hc one_pos le_rfl hnn hJn))

/-- **Corollary 3, deterministic bandwidth.** If b_n → 0 and n b_n³ → ∞ the kernel estimate satisfies
condition (S). -/
theorem kernel_condS (h : H1Density f) (hb : ∀ n, 0 < b n) (hb0 : Tendsto b atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop) (hc : 0 < c)
    (hJ : ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(1/3:ℝ) ≤ J n) :
    ∃ r ν, CondS f (fun n X => kernelPilot (b n) X) J r ν :=
  kernel_condS_data h hb (fun _ => le_rfl) hb0 hnb hc hJ (bh := fun n _ => b n) (fun n _ => hb n)
    (by simp)

theorem kernelPilot_deriv_memLp {n : ℕ} {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ) :
    MemLp (deriv (kernelPilot b X)) 2 unitVol := by
  rw [kernelPilot_deriv hb]; exact FrequencyRule.cont_memLp (pilot_fast hb X).slope_cont

/-- **Theorem 1 applies with a bandwidth from the data.** -/
theorem kernel_variation_data (h : H1Density f) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hb0 : Tendsto b₂ atTop (𝓝 0)) (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop)
    {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hbh : ∀ n X, 0 < bh n X)
    (hr : Tendsto (fun n => sampleLaw f n {X | bh n X ∉ Icc (b₁ n) (b₂ n)}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => sampleLaw f n {X | ENNReal.ofReal η <
      eVariationOn (fun y => kernelPilot (bh n X) X y - f y) (Icc 0 1)}) atTop (𝓝 0) := by
  have hJ : ∀ᶠ n : ℕ in atTop, 1 * (n:ℝ)^(1/3:ℝ) ≤ (⌈(n:ℝ)^(1/3:ℝ)⌉₊ : ℕ) :=
    Eventually.of_forall fun n => by rw [one_mul]; exact Nat.le_ceil _
  obtain ⟨r, ν, hS⟩ := kernel_condS_data (J := fun n => ⌈(n:ℝ)^(1/3:ℝ)⌉₊) h hb hb' hb0 hnb one_pos
    hJ hbh hr
  exact hS.variation h (blocks_pos one_pos hJ) (fun n X => kernelPilot_deriv_memLp (hbh n X) X) hη

/-- **All bandwidths of the range at once.** -/
theorem kernel_variation_all (h : H1Density f) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hb0 : Tendsto b₂ atTop (𝓝 0)) (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => sampleLaw f n {X | ∃ b ∈ Icc (b₁ n) (b₂ n), ENNReal.ofReal η <
      eVariationOn (fun y => kernelPilot b X y - f y) (Icc 0 1)}) atTop (𝓝 0) := by
  classical
  -- the worst bandwidth is a function of the sample
  let bad (n : ℕ) (X : Fin n → ℝ) (b : ℝ) : Prop := b ∈ Icc (b₁ n) (b₂ n) ∧
    ENNReal.ofReal η < eVariationOn (fun y => kernelPilot b X y - f y) (Icc 0 1)
  let bh (n : ℕ) (X : Fin n → ℝ) : ℝ := if hX : ∃ b, bad n X b then hX.choose else b₁ n
  have h1 (n X) : bh n X ∈ Icc (b₁ n) (b₂ n) := by
    simp only [bh]; split_ifs with hX
    · exact hX.choose_spec.1
    · exact ⟨le_rfl, hb' n⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (kernel_variation_data h hb hb' hb0 hnb (bh := bh) (fun n X => (hb n).trans_le (h1 n X).1)
      (by simp [h1]) hη) (fun _ => zero_le) fun n => measure_mono ?_
  rintro X ⟨b, hb1, hb2⟩
  have hX : ∃ b, bad n X b := ⟨b, hb1, hb2⟩
  have e : bh n X = hX.choose := dite_eq_left hX
  simp only [mem_ofPred_eq, e]
  exact hX.choose_spec.2

/-- **The hypothesis of Theorem 2(b).** If b₂ → 0 and n b₁³ is only bounded below, then for all
bandwidths in the range the error of the slope is at most r_n + `noiseSup`, where r_n tends to zero in L²
and the block suprema of `noiseSup` are bounded in probability. -/
theorem kernel_tight (h : H1Density f) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hb0 : Tendsto b₂ atTop (𝓝 0)) {a : ℝ} (ha : 0 < a)
    (hnb : ∀ᶠ n : ℕ in atTop, a ≤ n * b₁ n ^ 3) (hc : 0 < c)
    (hJ : ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(1/3:ℝ) ≤ J n) :
    (∃ r : ℕ → ℝ → ℝ, (∀ n x, 0 ≤ r n x) ∧ (∀ n, MemLp (r n) 2 unitVol) ∧
      Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x ^ 2) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, ∀ᵐ x ∂unitVol, ∀ b ∈ Icc (b₁ n) (b₂ n),
        |deriv (kernelPilot b X) x - deriv f x| ≤ r n x + noiseSup f (b₁ n) (b₂ n) X x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      sampleLaw f n {X | ENNReal.ofReal K < blockSq (J n) (noiseSup f (b₁ n) (b₂ n) X)} ≤
        ENNReal.ofReal ε := by
  constructor
  · obtain ⟨r, r1, r2, r3, r4⟩ := bias_sup h hb0
    refine ⟨r, r1, r2, r3, r4.mono fun n hn X => hn.mono fun x hx b hbn => ?_⟩
    exact slope_bound h (hb n) hbn X (hx b ((hb n).trans_le hbn.1) hbn.2)
  intro ε hε
  set a' := min a 1 with ha'
  have h0 : 0 < a' := lt_min ha one_pos
  have hC := noiseC_pos
  set A := noiseC * (1 + 1 / (c ^ 2 * a' ^ 2)) * (1 / a') with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A / ε, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, blocks_pos hc hJ, hJ, hnb] with n hn hJ0 hJn hnn
  have h1 : a' ≤ n * b₁ n ^ 3 := (min_le_left _ _).trans hnn
  obtain ⟨W, w1, w2, w3⟩ := noiseSup_mean h hn (hb n) (hb' n) hJ0
  have h2 : {X | ENNReal.ofReal (A/ε) < blockSq (J n) (noiseSup f (b₁ n) (b₂ n) X)} ⊆
      {X | ENNReal.ofReal (A/ε) ≤ W X} := fun X hX => (le_of_lt hX).trans (w2 X)
  refine (measure_mono h2).trans ((meas_ge_le_lintegral_div w1.aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine ENNReal.div_le_of_le_mul (w3.trans ?_)
  rw [← ENNReal.ofReal_mul hε.le, mul_div_cancel₀ _ hε.ne']
  refine ENNReal.ofReal_le_ofReal ((rate_le hn (hb n) hc h0 (min_le_right _ _) h1 hJn).trans ?_)
  rw [hA]; gcongr

end OracleCount.KernelSlope
