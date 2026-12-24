module

public import FrequencyRule.Cosine
public import FrequencyRule.Window

/-! # The cosine series of a function in H¹[0,1]

`parseval`: the squared coefficients of a continuous function sum to its squared norm.
`bias_small`: m² ‖f - P_m f‖² → 0 for f in H¹[0,1]. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk

/-! ### Completeness -/

private theorem fourier_even {f : ℝ → ℝ} (hf : Continuous f) (n : ℤ) :
    AddCircle.fourierCoeffOn (show (-1:ℝ) < 1 by norm_num) (fun x => ((f |x| : ℝ) : ℂ)) n =
      ((∫ x in (0:ℝ)..1, f x * Real.cos (Real.pi * n * x) : ℝ) : ℂ) := by
  let F (x : ℝ) : ℂ := Complex.exp (-(Real.pi * n * x : ℝ) * Complex.I) * ((f |x| : ℝ) : ℂ)
  have hF : Continuous F := by unfold F; fun_prop
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have e : ∀ x : ℝ, (AddCircle.fourier (-n) (x : AddCircle ((1:ℝ) - -1))) • ((f |x| : ℝ) : ℂ) = F x := by
    intro x
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    simp only [F]
    congr 2
    push_cast; ring
  simp_rw [e]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (-1) 0)
    (hF.intervalIntegrable 0 1)]
  have h1 : ∫ x in (-1:ℝ)..0, F x = ∫ x in (0:ℝ)..1, F (-x) := by
    rw [intervalIntegral.integral_comp_neg]; simp
  rw [h1, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (hF.intervalIntegrable 0 1), ← intervalIntegral.integral_ofReal]
  have h2 : ∫ x in (0:ℝ)..1, (F (-x) + F x) =
      ∫ x in (0:ℝ)..1, (2:ℂ) * ((f x * Real.cos (Real.pi * n * x) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [F, abs_neg, abs_of_nonneg hx.1]
    rw [← add_mul]
    push_cast
    rw [Complex.cos]
    ring_nf
  rw [h2, intervalIntegral.integral_const_mul]
  norm_num
  rw [← mul_assoc]; norm_num

/-- The squared cosine coefficients sum to the squared norm. -/
theorem parseval {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun k => coef f k ^ 2) (∫ x in (0:ℝ)..1, f x ^ 2) := by
  have hL : MemLp (fun x => ((f |x| : ℝ) : ℂ)) 2 (volume.restrict (Ioc (-1:ℝ) 1)) := by
    have hc : Continuous fun x : ℝ => ((f |x| : ℝ) : ℂ) := by fun_prop
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x (Ioc_subset_Icc_self hx)
  have h1 := AddCircle.hasSum_sq_fourierCoeffOn (show (-1:ℝ) < 1 by norm_num) hL
  simp_rw [fourier_even hf, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have hc : Continuous fun x => f |x| ^ 2 := by fun_prop
  have h2 : ((1:ℝ) - -1)⁻¹ • ∫ x in (-1:ℝ)..1, f |x| ^ 2 = ∫ x in (0:ℝ)..1, f x ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1)]
    have h3 : ∫ x in (-1:ℝ)..0, f |x| ^ 2 = ∫ x in (0:ℝ)..1, f |x| ^ 2 := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) fun x => f |x| ^ 2
      simpa using this.symm
    have h4 : ∫ x in (0:ℝ)..1, f |x| ^ 2 = ∫ x in (0:ℝ)..1, f x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      simp only [abs_of_nonneg hx.1]
    rw [h3, h4, smul_eq_mul]; ring
  rw [h2] at h1
  have h5 := h1.nat_add_neg
  have e0 : coef f 0 = ∫ x in (0:ℝ)..1, f x := by simp [coef, cosB]
  have ek (k : ℕ) (hk : k ≠ 0) : coef f k ^ 2 =
      2 * (∫ x in (0:ℝ)..1, f x * Real.cos (Real.pi * k * x)) ^ 2 := by
    have : coef f k = √2 * ∫ x in (0:ℝ)..1, f x * Real.cos (Real.pi * k * x) := by
      rw [coef, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [cosB, hk, ↓reduceIte]; ring
    rw [this, mul_pow, Real.sq_sqrt zero_le_two]
  have h6 := h5.sub (hasSum_ite_eq 0 (coef f 0 ^ 2))
  convert h6 using 1
  · funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [e0]
    · rw [ek k hk, ite_eq_right hk]
      push_cast
      have : ∀ x : ℝ, Real.cos (Real.pi * -(k:ℝ) * x) = Real.cos (Real.pi * k * x) := fun x => by
        rw [← Real.cos_neg]; congr 1; ring
      simp_rw [this]; ring
  · simp [e0]

/-! ### Integration by parts -/

/-- Integration by parts against a smooth function. -/
theorem parts {f φ φ' : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ') :
    ∫ x in a..b, f x * φ' x = f b * φ b - f a * φ a - ∫ x in a..b, deriv f x * φ x := by
  have e : deriv φ = φ' := funext fun x => (hφ x).deriv
  have h1 : ContDiff ℝ 1 φ := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hφ x).differentiableAt, by rwa [e]⟩
  obtain ⟨K, hK⟩ := h1.contDiffOn.exists_lipschitzOnWith (n := 1) (by norm_num)
    (convex_uIcc a b) isCompact_uIcc
  have := hf.integral_mul_deriv_eq_deriv_mul hK.absolutelyContinuousOnInterval
  rwa [e] at this

theorem cosB_deriv {k : ℕ} (hk : 0 < k) (x : ℝ) :
    HasDerivAt (cosB k) (-(Real.pi * k) * sinB k x) x := by
  have h : HasDerivAt (fun x => √2 * Real.cos (Real.pi * k * x))
      (√2 * (-Real.sin (Real.pi * k * x) * (Real.pi * k * 1))) x :=
    (((hasDerivAt_id' x).const_mul (Real.pi * k)).cos).const_mul _
  have e : cosB k = fun x => √2 * Real.cos (Real.pi * k * x) := by
    funext x; simp [cosB, hk.ne']
  rw [e]; convert h using 1; simp only [sinB]; ring

theorem sinB_deriv {k : ℕ} (hk : 0 < k) (x : ℝ) :
    HasDerivAt (sinB k) (Real.pi * k * cosB k x) x := by
  have h : HasDerivAt (fun x => √2 * Real.sin (Real.pi * k * x))
      (√2 * (Real.cos (Real.pi * k * x) * (Real.pi * k * 1))) x :=
    (((hasDerivAt_id' x).const_mul (Real.pi * k)).sin).const_mul _
  refine h.congr_deriv ?_
  simp only [cosB, hk.ne', ↓reduceIte]; ring

theorem sinB_ends (k : ℕ) : sinB k 0 = 0 ∧ sinB k 1 = 0 := by
  simp [sinB, mul_comm Real.pi, Real.sin_nat_mul_pi]

theorem coef_deriv {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) {k : ℕ} (hk : 0 < k) :
    Real.pi * k * coef f k = -∫ x in (0:ℝ)..1, deriv f x * sinB k x := by
  have h := parts hf (sinB_deriv hk) (by fun_prop)
  rw [(sinB_ends k).1, (sinB_ends k).2] at h
  rw [coef, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_congr fun x _ => ?_).trans (h.trans (by ring))
  ring

/-! ### The bias -/

/-- Sums of the squared coefficients of the derivative. -/
theorem slope_sum {f : ℝ → ℝ} (h : H1Density f) (m : ℕ) :
    ∑ k ∈ Finset.range m, (Real.pi * k * coef f k) ^ 2 ≤ ∫ x in (0:ℝ)..1, deriv f x ^ 2 := by
  refine le_trans ?_ (sin_bessel (deriv_memLp h) m)
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => 0 < k)]
  have h0 : ∑ k ∈ (Finset.range m).filter (fun k => ¬ 0 < k), (Real.pi * k * coef f k) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain rfl : k = 0 := by simpa using (Finset.mem_filter.mp hk).2
    simp
  rw [h0, add_zero]
  refine (Finset.sum_congr rfl fun k hk => ?_).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _)
  · rw [coef_deriv h.ac (Finset.mem_filter.mp hk).2, neg_sq]
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega

theorem h1_parseval {f : ℝ → ℝ} (h : H1Density f) :
    HasSum (fun k => coef f k ^ 2) (∫ x in (0:ℝ)..1, f x ^ 2) := by
  have h1 := parseval h.dens.cont
  have e (g : ℝ → ℝ → ℝ) : ∫ x in (0:ℝ)..1, g (ext f x) x = ∫ x in (0:ℝ)..1, g (f x) x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx; simp only [ext_eq hx]
  have e2 : coef (ext f) = coef f := funext fun k => e fun y x => y * cosB k x
  rw [e2, e fun y _ => y ^ 2] at h1
  exact h1

/-- **The bias.** m² ‖f - P_m f‖² → 0 for every density in H¹[0,1]. -/
theorem bias_small {f : ℝ → ℝ} (h : H1Density f) :
    Tendsto (fun m : ℕ => (m:ℝ) ^ 2 * sqDist (lowPart m f) f) atTop (𝓝 0) := by
  let d (k : ℕ) := (Real.pi * k * coef f k) ^ 2
  have hd : Summable d := summable_of_sum_range_le (fun _ => sq_nonneg _) (slope_sum h)
  have hS := ((tendsto_add_atTop_iff_nat 1).mpr hd.hasSum.tendsto_sum_nat).const_sub (∑' k, d k)
  rw [sub_self] at hS
  refine squeeze_zero (fun m => mul_nonneg (sq_nonneg _) (sqDist_nonneg _ _)) (fun m => ?_) hS
  rw [sqDist_comm, sqDist_lowPart (h1_memLp h)]
  have h1 := ((h1_parseval h).tendsto_sum_nat.sub_const
    (∑ k ∈ Finset.range (m+1), coef f k ^ 2)).const_mul ((m:ℝ)^2)
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop (m+1)] with M hM
  rw [← Finset.sum_range_add_sum_Ico _ hM, add_sub_cancel_left, Finset.mul_sum]
  have h2 : ∑ k ∈ Finset.range (m+1), d k + ∑ k ∈ Finset.Ico (m+1) M, d k ≤ ∑' k, d k := by
    rw [Finset.sum_range_add_sum_Ico _ hM]; exact hd.sum_le_tsum _ fun _ _ => sq_nonneg _
  refine le_trans (Finset.sum_le_sum (g := d) fun k hk => ?_) (by linarith)
  have hk1 : (m:ℝ) ≤ k := by exact_mod_cast (by have := (Finset.mem_Ico.mp hk).1; omega : m ≤ k)
  have hp : (1:ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  simp only [d]
  rw [← mul_pow, mul_pow, mul_pow]
  gcongr
  nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end OracleCount.FrequencyRule
