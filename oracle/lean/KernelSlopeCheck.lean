import KernelSlope

/-! Audit of the kernel pilots. Run with `lake env lean oracle/lean/KernelSlopeCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.KernelSlope
open scoped Topology ENNReal

#print axioms refKernel_series
#print axioms slope_mean
#print axioms slope_risk
#print axioms biasSq_tendsto
#print axioms kernel_slope_consistent
#print axioms variation_le
#print axioms variation_small
#print axioms kernel_slope_prob
#print axioms kernel_variation
#print axioms kernelPilot_continuousOn
#print axioms noiseSup_mean
#print axioms bias_sup
#print axioms CondS.slope_prob
#print axioms CondS.variation
#print axioms kernel_condS
#print axioms kernel_condS_data
#print axioms kernel_variation_data
#print axioms kernel_variation_all
#print axioms kernel_tight
#print axioms kernel_slopeConsistent
#print axioms kernel_cuts

/-! The main theorems with the definitions written out. -/

noncomputable section

/-- The normal density with standard deviation b. -/
def phi (b u : ℝ) : ℝ := Real.exp (-(u / b) ^ 2 / 2) / (b * √(2 * Real.pi))

/-- The kernel estimate with the kernel reflected at 0 and 1, at the point y. -/
def est {n : ℕ} (b : ℝ) (X : Fin n → ℝ) (y : ℝ) : ℝ :=
  (∑ i, ∑' m : ℤ, (phi b (y - (X i + 2*m)) + phi b (y - (-X i + 2*m)))) / n

/-- The law of n independent observations with density f on [0,1]. -/
def law (f : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ =>
  (volume.restrict (Ioc (0:ℝ) 1)).withDensity fun x => ENNReal.ofReal (f x)

theorem est_eq {n : ℕ} (b : ℝ) (X : Fin n → ℝ) : est b X = kernelPilot b X := rfl

variable {f : ℝ → ℝ} {b b₁ b₂ : ℕ → ℝ}

/-- 1. The slope is consistent. -/
example (h : H1Density f) (hb : ∀ n, 0 < b n) (hb0 : Tendsto b atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop) :
    Tendsto (fun n : ℕ => ∫ X : Fin n → ℝ,
      (∫ x in (0:ℝ)..1, (deriv (est (b n) X) x - deriv f x) ^ 2) ∂law f n) atTop (𝓝 0) :=
  kernel_slope_consistent h hb hb0 hnb

/-- The mean above is not a junk value. -/
example (h : H1Density f) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    Integrable (fun X : Fin n → ℝ => ∫ x in (0:ℝ)..1, (deriv (est b X) x - deriv f x) ^ 2)
      (law f n) ∧ (∀ X : Fin n → ℝ, ContDiff ℝ 1 (est b X)) :=
  ⟨(slope_risk h hn hb).1, fun X => kernelPilot_contDiff hb X⟩

/-- 2. The total variation of the error is small, and the pilot is continuous. -/
example (h : H1Density f) (hb : ∀ n, 0 < b n) (hb0 : Tendsto b atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop) :
    (∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => law f n {X | ENNReal.ofReal η <
      eVariationOn (fun y => est (b n) X y - f y) (Icc 0 1)}) atTop (𝓝 0)) ∧
    ∀ n (X : Fin n → ℝ), ContinuousOn (est (b n) X) (Icc 0 1) :=
  ⟨fun _ hη => kernel_variation h hb hb0 hnb hη, kernelPilot_continuousOn hb⟩

/-- 3 and 4. Condition (S), with a bandwidth `bh` that depends on the sample in any way. -/
example (h : H1Density f) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hb0 : Tendsto b₂ atTop (𝓝 0)) (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop)
    {J : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hJ : ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(1/3:ℝ) ≤ J n)
    {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hbh : ∀ n X, 0 < bh n X)
    (hr : Tendsto (fun n => law f n {X | bh n X ∉ Icc (b₁ n) (b₂ n)}) atTop (𝓝 0)) :
    ∃ (r : ℕ → ℝ → ℝ) (ν : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ),
      (∀ n x, 0 ≤ r n x) ∧ (∀ n X x, 0 ≤ ν n X x) ∧
      (∀ᶠ n in atTop, ∀ X : Fin n → ℝ, ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
        |deriv (fun y => est (bh n X) X y - f y) x| ≤ r n x + ν n X x) ∧
      (∀ n, IntegrableOn (fun x => r n x ^ 2) (Ioc 0 1)) ∧
      Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x ^ 2) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → Tendsto (fun n => law f n {X | ENNReal.ofReal η <
        (∑ j ∈ Finset.range (J n), (⨆ x ∈ Icc ((j:ℝ) / J n) (((j:ℝ) + 1) / J n),
          ENNReal.ofReal (ν n X x)) ^ 2) / J n}) atTop (𝓝 0) := by
  obtain ⟨r, ν, hS⟩ := kernel_condS_data h hb hb' hb0 hnb hc hJ hbh hr
  exact ⟨r, ν, hS.r_nonneg, hS.ν_nonneg, hS.bound, fun n => (hS.r_l2 n).integrable_sq, hS.r_lim, hS.small⟩

/-- The hypothesis of Theorem 1 for all bandwidths of the range at once. -/
example (h : H1Density f) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hb0 : Tendsto b₂ atTop (𝓝 0)) (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => law f n {X | ∃ b ∈ Icc (b₁ n) (b₂ n), ENNReal.ofReal η <
      eVariationOn (fun y => est b X y - f y) (Icc 0 1)}) atTop (𝓝 0) :=
  kernel_variation_all h hb hb' hb0 hnb hη

/-- The kernel pilot has the cuts and the count of the oracle on a grid of order n^(1/3). -/
example (h : H1Density f) (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hb0 : Tendsto b₂ atTop (𝓝 0)) (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop)
    {G : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => law f n {X | ∃ b ∈ Icc (b₁ n) (b₂ n), ∃ B C,
      SharpRisk.GridFit (est b X) X (G n) B ∧ SharpRisk.GridFit f X (G n) C ∧
      ¬ ((GridPilot.cutDiff (G n) B C : ℝ) ≤ ε * occupied X C ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)}) atTop (𝓝 0) :=
  kernel_cuts h hz hne hb hb' hb0 hnb hl hG hε

/-- The hypotheses can be met: b_n = (n+1)^{-1/4}. -/
example : ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨fun n => ((n:ℝ) + 1) ^ (-(1/4):ℝ), fun n => by positivity,
    (tendsto_rpow_neg_atTop (by norm_num)).comp ht, ?_⟩
  have h1 : Tendsto (fun n : ℕ => (1/2) * ((n:ℝ) + 1) ^ (1/4:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp ht).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n + 1 := by positivity
  have e : ((n:ℝ) + 1) ^ (1/4:ℝ) = (n + 1) * (((n:ℝ) + 1) ^ (-(1/4):ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    nth_rw 2 [← Real.rpow_one ((n:ℝ) + 1)]
    rw [← Real.rpow_add h0]; norm_num
  rw [e, ← mul_assoc]
  gcongr
  linarith

end

/-! Uniform slope consistency in oracle/notes/ratio-one-general.md, §1. -/

#check fifthBandwidth
#check fifth_bandwidth
#check uniform_noise
#check uniform_mean
#check kernel_uniform_slope
#check kernel_interior_prob
#check kernelPilot_endpoint_slopes
#check kernel_global_iff

#print axioms centeredScore_eq_noise
#print axioms fifth_bandwidth
#print axioms first_sine_lower
#print axioms kernelPilot_endpoint_slopes
#print axioms kernel_global_iff
#print axioms kernel_interior_prob
#print axioms kernel_uniform_slope
#print axioms mean_slope_integral
#print axioms noise_bend
#print axioms noise_spatial
#print axioms refKernel_cont_right
#print axioms refKernel_cosSum
#print axioms refKernel_mass
#print axioms scoreCoef_fast
#print axioms sineKernel_bound
#print axioms sineKernel_cont
#print axioms sineKernel_contraction
#print axioms sineKernel_error
#print axioms sineKernel_first
#print axioms sineKernel_interior
#print axioms sineKernel_interior_mass
#print axioms sineKernel_local
#print axioms sineKernel_off
#print axioms sineKernel_uniform
#print axioms slopeScore_abs
#print axioms slopeScore_cont
#print axioms slopeScore_energy
#print axioms slopeScore_eq
#print axioms slope_mesh
#print axioms slope_mesh_scale
#print axioms slope_mesh_union
#print axioms slope_score_average
#print axioms slope_score_integral
#print axioms smooth_h1_density
#print axioms uniform_mean
#print axioms uniform_mean_ends
#print axioms uniform_moment
#print axioms uniform_noise
#print axioms uniform_score
#print axioms uniform_tail
#print axioms uniform_tail_one
#print axioms uniform_tests

#check uniform_noise_rate
#check uniform_bias
#check kernel_uniform_rate
#check kernel_fifth_scaled
#check fifth_rate_power

#print axioms fifth_rate
#print axioms fifth_rate_power
#print axioms first_sine_lip
#print axioms kernel_fifth_scaled
#print axioms kernel_uniform_rate
#print axioms refKernel_first_moment
#print axioms sineKernel_lip_error
#print axioms sineKernel_mass_rate
#print axioms slope_rate_scale
#print axioms uniform_bias
#print axioms uniform_noise_rate
#print axioms uniform_tail_bound
#print axioms weight_first_rate

/-! Estimate (1.1) and the two grid ranges in oracle/notes/ratio-one-general.md, §1. -/

#check bendScore
#check bendScore_second_moment
#check mean_bend_parts
#check mean_bend_bound
#check bend_noise_rate
#check kernel_second_deriv
#check kernel_oscillation
#check FifthRange
#check FifthRange.oscillation
#check ReflectedRates
#check reflected_rates_one
#check reflected_rates_two

#print axioms FifthRange.bandwidth
#print axioms FifthRange.log_small
#print axioms FifthRange.noise
#print axioms FifthRange.oscillation
#print axioms FifthRange.scaled
#print axioms bendScore_abs
#print axioms bendScore_cont
#print axioms bendScore_energy
#print axioms bendScore_fast
#print axioms bendScore_second_moment
#print axioms bend_deriv_bound
#print axioms bend_noise_rate
#print axioms bend_score_average
#print axioms bend_score_bound
#print axioms bend_score_integral
#print axioms bend_spatial_le
#print axioms bend_split
#print axioms centered_bend
#print axioms fifth_range
#print axioms kernel_oscillation
#print axioms kernel_second_deriv
#print axioms mean_bend_bound
#print axioms mean_bend_integral
#print axioms mean_bend_parts
#print axioms osc_grid_scale
#print axioms refKernel_average_deriv
#print axioms refKernel_distance
#print axioms reflected_rates
#print axioms reflected_rates_one
#print axioms reflected_rates_two
#print axioms score_rate_scale
#print axioms uniform_tests_rate
#print axioms weight_absorb
