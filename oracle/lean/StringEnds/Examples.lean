import StringEnds.Rough

/-! # Two failures of the theorem on the string

* `steep_end`: (1+β)(1-x)^β with β < 1/2 has a finite constant J, but the scaled risk of the string of
  radius n^(-1/2) tends to infinity. So H¹ is needed at the ends.
* `wide_tube`: for each γ < 1/2 there is a monotone density in H¹[0,1] for which the scaled risk of the
  string of radius n^(-γ) tends to infinity. So the radius must be O(n^(-1/2)). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.StringEnds
open OracleCount.TautString OracleCount.GeneralPilot

variable {β γ r x : ℝ}

/-- The density (1+β)(1-x)^β on [0,1]. -/
def pow (β x : ℝ) : ℝ := (1+β)*(1-x)^β

theorem pow_deriv (hx : x < 1) : HasDerivAt (pow β) (-((1+β)*β)*(1-x)^(β-1)) x := by
  have h1 := ((hasDerivAt_id x).const_sub 1).rpow_const (p := β) (.inl (by simp; linarith))
  refine (h1.const_mul (1+β)).congr_deriv ?_
  simp only [id]; ring

theorem pow_cont (hβ : 0 < β) : Continuous (pow β) :=
  continuous_const.mul ((continuous_const.sub continuous_id).rpow_const fun _ => .inr hβ.le)

theorem rpow_int (hr : -1 < r) : IntervalIntegrable (fun x : ℝ => (1-x)^r) volume 0 1 := by
  have := (intervalIntegral.intervalIntegrable_rpow' hr (a := 1) (b := 0)).comp_sub_left 1
  simpa using this

theorem pow_mass (hβ : 0 < β) : ∫ x in (0:ℝ)..1, pow β x = 1 := by
  have h1 : ∫ x in (0:ℝ)..1, (1-x)^β = ∫ x in (0:ℝ)..1, x^β := by
    have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^β) (1:ℝ) (a := 0) (b := 1)
    simpa using this
  unfold pow
  rw [intervalIntegral.integral_const_mul, h1, integral_rpow (.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith)]
  field_simp; ring

theorem pow_end (hβ : 0 < β) : PowerEnd (pow β) β (1+β) (1+β) 1 where
  nonneg x hx := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [hx.2]) _)
  int := (pow_cont hβ).intervalIntegrable _ _
  sq := ((pow_cont hβ).pow 2).intervalIntegrable _ _
  mass := pow_mass hβ
  beta := hβ
  low := by linarith
  range := ⟨one_pos, le_rfl⟩
  bound u _ := by unfold pow; rw [sub_sub_cancel]; exact ⟨le_rfl, le_rfl⟩

theorem pow_anti (hβ : 0 < β) : PiecewiseMonotone (pow β) := by
  refine ⟨1, fun i => (i:ℝ), Nat.mono_cast, by simp, by simp, fun i hi => .inr ?_⟩
  obtain rfl : i = 0 := by omega
  intro x hx y hy h
  simp only [Nat.cast_zero, zero_add, Nat.cast_one] at hx hy
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hy.2]) (by linarith) hβ.le)
    (by linarith)

/-- For β > 1/2 the density is in H¹[0,1]. -/
theorem pow_h1 (hβ : 1/2 < β) : H1Density (pow β) := by
  have hβ0 : 0 < β := by linarith
  have h1 := (h1_iff (f := pow β)).2 ⟨fun x => -((1+β)*β)*(1-x)^(β-1),
    (rpow_int (by linarith)).const_mul _, ?_, fun x hx => ?_⟩
  · exact ⟨h1.1, h1.2, (pow_end hβ0).nonneg, pow_mass hβ0⟩
  · refine ((rpow_int (r := 2*(β-1)) (by linarith)).const_mul (((1+β)*β)^2)).congr fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    beta_reduce
    have h2 : ((1-x)^(β-1))^2 = (1-x)^(2*(β-1)) := by
      rw [← Real.rpow_natCast ((1-x)^(β-1)), ← Real.rpow_mul (by linarith [hx.2])]
      push_cast; ring_nf
    rw [← h2]; ring
  · have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (pow_cont hβ0).continuousOn
      (fun y hy => pow_deriv (β := β) (hy.2.trans_le hx.2))
      (((rpow_int (r := β-1) (by linarith)).const_mul (-((1+β)*β))).mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2))
    linarith

/-- J is finite for every β > 0. -/
theorem pow_rough (hβ : 0 < β) :
    IntervalIntegrable (fun x => (pow β x * |deriv (pow β) x|)^(2/3:ℝ)) volume 0 1 := by
  refine ((rpow_int (r := (2*β-1)*(2/3)) (by linarith)).const_mul
    (((1+β)^2*β)^(2/3:ℝ))).congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx1 hx
  rw [uIoc_of_le zero_le_one] at hx
  have hx' : 0 < 1-x := by linarith [hx.2.lt_of_ne hx1]
  have h1 : pow β x * |deriv (pow β) x| = (1+β)^2*β*(1-x)^(2*β-1) := by
    rw [(pow_deriv (hx.2.lt_of_ne hx1)).deriv, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_pos (by positivity), pow, show 2*β-1 = β + (β-1) by ring, Real.rpow_add hx']
    ring
  have h2 : ((1-x)^(2*β-1))^(2/3:ℝ) = (1-x)^((2*β-1)*(2/3)) := (Real.rpow_mul hx'.le _ _).symm
  rw [h1, ← h2]
  exact (Real.mul_rpow (by positivity) (by positivity)).symm

theorem power_radius (h : γ*power β < 2/3) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ((n:ℝ)^(-γ))^power β) atTop atTop := by
  have h1 := (tendsto_rpow_atTop (show 0 < 2/3 - γ*power β by linarith)).comp
    tendsto_natCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [← Real.rpow_mul hn'.le, ← Real.rpow_add hn']; ring_nf

theorem radius_small (hγ : 0 < γ) : (∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)^(-γ)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(-γ)) atTop (𝓝 0) := by
  refine ⟨?_, (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  positivity

/-- The scaled risk of every string of radius n^(-γ) tends to infinity, for the histogram and for
the slope. -/
def Fails (f : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∀ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
    (∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, IsString X ((n:ℝ)^(-γ)) (B n X) (v n X)) →
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ X, ENNReal.ofReal (TautString.lossOf f (tautHist X (B n X) (v n X))) ∂sampleLaw f n)
      atTop (𝓝 ⊤) ∧
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ X, ENNReal.ofReal (TautString.lossOf f (stepFn (B n X) (v n X))) ∂sampleLaw f n)
      atTop (𝓝 ⊤)

/-- Almost every sample has such strings, if n is large. So `Fails` is not empty. -/
theorem strings_exist (hβ : 0 < β) (hγ : γ < 1) :
    ∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw (pow β) n, IsString X ((n:ℝ)^(-γ)) (B n X) (v n X) := by
  classical
  have hf := pow_end hβ
  have := densLaw_prob hf.nonneg hf.int hf.mass
  have h1 := (tendsto_rpow_atTop (show 0 < 1-γ by linarith)).comp tendsto_natCast_atTop_atTop
  let P (n : ℕ) (X : Fin n → ℝ) : Prop := ∃ q : Bins × (ℝ × ℝ → ℝ), IsString X ((n:ℝ)^(-γ)) q.1 q.2
  let q (n : ℕ) (X : Fin n → ℝ) : Bins × (ℝ × ℝ → ℝ) := if h : P n X then h.choose else (∅, 0)
  refine ⟨fun n X => (q n X).1, fun n X => (q n X).2, ?_⟩
  filter_upwards [h1.eventually_gt_atTop 1, eventually_gt_atTop 0] with n h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3 : 1/(n:ℝ) < (n:ℝ)^(-γ) := by
    rw [div_lt_iff₀ hn', ← Real.rpow_add_one hn'.ne']
    simpa [add_comm, sub_eq_add_neg] using h2
  filter_upwards [sample_good n] with X hX
  obtain ⟨B, v, h⟩ := string_exists hn hX.1 hX.2 (ε := (n:ℝ)^(-γ)) (by linarith [one_div_pos.2 hn'])
  have h4 : P n X := ⟨(B, v), h⟩
  simp only [q, dite_eq_left h4]
  exact h4.choose_spec

/-- **A finite J is not enough.** For 0 < β < 1/2 the density (1+β)(1-x)^β is monotone and has a finite
J, but the scaled risk of the string of radius n^(-1/2) tends to infinity. -/
theorem steep_end (hβ : 0 < β) (hβ' : β < 1/2) : PiecewiseMonotone (pow β) ∧
    IntervalIntegrable (fun x => (pow β x * |deriv (pow β) x|)^(2/3:ℝ)) volume 0 1 ∧
    Fails (pow β) (1/2) := by
  refine ⟨pow_anti hβ, pow_rough hβ, fun B v hs => ?_⟩
  have hr := radius_small (show (0:ℝ) < 1/2 by norm_num)
  refine risk_infinite (pow_end hβ) hr.1 hr.2 (power_radius ?_) hs
  unfold power
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; linarith

/-- **Wider tubes fail.** For 0 < γ < 1/2 the density (2-γ)(1-x)^(1-γ) is monotone and in H¹[0,1], but
the scaled risk of the string of radius n^(-γ) tends to infinity. -/
theorem wide_tube (hγ : 0 < γ) (hγ' : γ < 1/2) : H1Density (pow (1-γ)) ∧
    PiecewiseMonotone (pow (1-γ)) ∧ Fails (pow (1-γ)) γ := by
  have hβ : 0 < 1-γ := by linarith
  refine ⟨pow_h1 (by linarith), pow_anti hβ, fun B v hs => ?_⟩
  have hr := radius_small hγ
  refine risk_infinite (pow_end hβ) hr.1 hr.2 (power_radius ?_) hs
  unfold power
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos (sub_pos.2 hγ') (show 0 < 4-3*γ by linarith)]

end OracleCount.StringEnds
