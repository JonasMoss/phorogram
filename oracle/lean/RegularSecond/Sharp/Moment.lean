module

public import RegularSecond.Sharp.Example

/-! # The log-moment of the example, and the sharpness of 1/4 -/

open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

theorem Layout.posLog_le (L : Layout) {j : ℕ} {y : ℝ} (hy : y ∈ L.S j) :
    posLog |y| ≤ L.e j + 1 := by
  have h2 := L.two_le_x j
  have hy0 : 0 ≤ y := by linarith [hy.1]
  have h3 : |y| ≤ 2 ^ (L.e j + 1) := by
    rw [abs_of_nonneg hy0, pow_succ]
    have : y ≤ L.x j + L.w j := hy.2
    have h4 := L.w_le j
    change y ≤ L.x j * 2
    linarith
  have h5 : (1:ℝ) ≤ 2 ^ (L.e j + 1) := one_le_pow₀ one_le_two
  refine (posLog_le_posLog (by linarith [abs_nonneg y]) h3).trans ?_
  rw [posLog_eq_log (by rwa [abs_of_pos (by positivity)]), log_pow]
  have : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  push_cast
  exact mul_le_of_le_one_right (by positivity) this

theorem Layout.logMoment (L : Layout) {θ : ℝ} (hθ : 0 ≤ θ)
    (hs : Summable fun j => ((L.e j : ℝ) + 1) ^ θ * L.p j) : LogMoment L.f θ := by
  have h1 : (fun x => posLog |x| ^ θ * L.f x) = fun x => ∑' j, posLog |x| ^ θ * L.bump j x := by
    ext x; rw [tsum_mul_left]; rfl
  have hm : Measurable fun x : ℝ => posLog |x| ^ θ :=
    ((continuous_posLog.comp continuous_abs).measurable).pow_const θ
  have h0 (j : ℕ) (x : ℝ) : 0 ≤ posLog |x| ^ θ * L.bump j x :=
    mul_nonneg (rpow_nonneg posLog_nonneg θ) (L.bump_nonneg j x)
  have hle (j : ℕ) (x : ℝ) : posLog |x| ^ θ * L.bump j x ≤ ((L.e j : ℝ) + 1) ^ θ * L.bump j x := by
    by_cases hx : x ∈ L.S j
    · exact mul_le_mul_of_nonneg_right (rpow_le_rpow posLog_nonneg (L.posLog_le hx) hθ)
        (L.bump_nonneg j x)
    · simp [L.bump_zero hx]
  have hi (j : ℕ) : Integrable fun x => posLog |x| ^ θ * L.bump j x :=
    ((L.integrable_bump j).const_mul _).mono'
      (hm.mul (L.continuous_bump j).measurable).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (h0 j x)]; exact hle j x)
  unfold LogMoment
  rw [h1]
  refine integrable_tsum_nonneg h0 hi (.of_nonneg_of_le (fun j => integral_nonneg (h0 j))
    (fun j => ?_) hs) (by rw [← h1]; exact (hm.mul L.continuous_f.measurable).aestronglyMeasurable)
  rw [← L.integral_bump j, ← integral_const_mul]
  exact integral_mono (hi j) ((L.integrable_bump j).const_mul _) (hle j)

theorem example_moment {t d θ : ℝ} (hd : 0 < d) (hdt : d < t) (ht : t ≤ 1/4) (hθ : θ = t - d) :
    LogMoment (exampleLayout hd hdt ht).f θ := by
  have hθ0 : 0 ≤ θ := by linarith
  refine Layout.logMoment _ hθ0 ?_
  change Summable fun j => ((place d j : ℝ) + 1) ^ θ * (rawMass t d j / rawTotal t d)
  refine .of_nonneg_of_le (fun j => mul_nonneg (by positivity) (div_pos (rawMass_pos t d j)
    (zero_lt_one.trans_le (one_le_total hd hdt))).le) (fun j => ?_)
    ((summable_shift (s := -(1 + d / 4)) (by linarith)).mul_left 3)
  set u : ℝ := (j:ℝ) + 1 with hu
  have hu1 : 1 ≤ u := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hu0 : 0 < u := by linarith
  have h1 : (place d j : ℝ) + 1 ≤ 3 * u ^ (1 + d) := by
    have h2 : (⌈u ^ d⌉₊ : ℝ) ≤ u ^ d + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : 1 ≤ u ^ d := one_le_rpow hu1 hd.le
    have h4 : (place d j : ℝ) = u * ⌈u ^ d⌉₊ := by unfold place; push_cast; rfl
    rw [h4, rpow_add hu0, rpow_one]
    nlinarith
  have h5 : ((place d j : ℝ) + 1) ^ θ ≤ 3 * u ^ ((1 + d) * θ) := by
    refine (rpow_le_rpow (by positivity) h1 hθ0).trans ?_
    rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul hu0.le]
    have : (3:ℝ) ^ θ ≤ 3 := by
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (by linarith : θ ≤ 1)
    gcongr
  calc _ ≤ 3 * u ^ ((1 + d) * θ) * rawMass t d j := by
        have := mass_le_raw hd hdt j
        have := (div_pos (rawMass_pos t d j) (zero_lt_one.trans_le (one_le_total hd hdt))).le
        gcongr
    _ = 3 * u ^ ((1 + d) * θ + -(1 + t - d / 2)) := by rw [rpow_add hu0, rawMass]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu1 ?_) (by norm_num)
        rw [hθ]; nlinarith

/-- **The order 1/4 is sharp.** -/
theorem threshold_sharp : ThresholdSharp := by
  intro θ hθ hθ0
  have hd : 0 < 1/4 - θ := by linarith
  have hdt : 1/4 - θ < 1/4 := by linarith
  let L := exampleLayout hd hdt le_rfl
  refine ⟨L.f, L.f', L.density, fun x hx => L.f_zero hx, example_moment hd hdt le_rfl (by ring),
    (1/4 - θ) / 4 / 24, by positivity, fun 𝒢 h𝒢 => ⟨fun n => aemeasurable_bestLoss L.density h𝒢 n,
      L.gain_eventually (example_growth hd hdt le_rfl) 𝒢 h𝒢⟩⟩

end OracleCount.RegularSecond
