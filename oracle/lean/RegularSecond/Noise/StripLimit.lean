module

public import RegularSecond.Noise.Strip

/-! # The limit of the covariance integral

For fixed t the integrand becomes the square of f times a function of the two phases. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {K : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ} {F : ℝ} {ι : Type*} {l : Filter ι}

theorem phase_le (ha : ∀ l, K < l → a l = 0) (t θ : ℝ) : |phase a t θ| ≤ coefB K a := weight_le ha _

theorem phase_measurable_right (a : ℕ → ℝ) (t : ℝ) : Measurable (phase a t) :=
  (phase_measurable a).comp measurable_prodMk_left

/-- The phase functions are continuous in t, in the mean. -/
theorem phase_mean [l.IsCountablyGenerated] (ha : ∀ l, K < l → a l = 0) {s : ι → ℝ} {t : ℝ}
    (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => ∫ θ in (0:ℝ)..1, |phase a (s i) θ - phase a t θ|) l (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun i θ => |phase a (s i) θ - phase a t θ|) (f := fun _ => (0:ℝ)) (μ := volume)
    (a := 0) (b := 1) (l := l) (fun _ => 2 * coefB K a) ?_ ?_ (by simp) ?_
  · simpa using h
  · exact .of_forall fun i => (((phase_measurable_right a _).sub
      (phase_measurable_right a _)).abs).aestronglyMeasurable
  · refine .of_forall fun i => .of_forall fun θ _ => ?_
    rw [norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith [phase_le ha (s i) θ, phase_le ha t θ])
  · have hc : ∀ᵐ θ : ℝ, θ ∉ range fun k : ℤ => (k:ℝ) - t :=
      (countable_range _).ae_notMem _
    filter_upwards [hc] with θ hθ _
    have h1 : Tendsto (fun i => θ + s i) l (𝓝 (θ + t)) := hs.const_add θ
    have h2 : Ioo (⌊θ + t⌋:ℝ) (⌊θ + t⌋ + 1) ∈ 𝓝 (θ + t) := by
      refine Ioo_mem_nhds ((Int.floor_le _).lt_of_ne fun h => hθ ⟨⌊θ + t⌋, ?_⟩) (Int.lt_floor_add_one _)
      simp only; linarith
    have h3 : ∀ᶠ i in l, ⌊θ + s i⌋ = ⌊θ + t⌋ :=
      (h1.eventually h2).mono fun i hi => Int.floor_eq_iff.mpr ⟨hi.1.le, hi.2⟩
    refine tendsto_const_nhds.congr' (h3.mono fun i hi => ?_)
    simp [phase, hi]

theorem strip_limit [l.IsCountablyGenerated] (ha : ∀ l, K < l → a l = 0) (hf : Flat f F)
    (hc : ContinuousOn f (Icc 0 1)) {m m' : ι → ℕ} (hm : Tendsto m l atTop)
    (hm' : Tendsto m' l atTop) (hr : Tendsto (fun i => (m' i : ℝ) / m i) l (𝓝 1)) (t : ℝ) {L : ℝ}
    (h : Tendsto (fun i => ∫ x in (0:ℝ)..1, f x ^ 2 * phase a t (Int.fract (m i * x)) *
      phase a t (Int.fract (m' i * x))) l (𝓝 L)) :
    Tendsto (fun i => ∫ x in (0:ℝ)..1, stripF K a f (m i) (m' i) t x) l (𝓝 L) := by
  set B := coefB K a
  have hB : 0 ≤ B := coefB_nonneg K a
  have hF := hf.F_nonneg
  let s (i : ι) : ℝ := t * (m' i / m i)
  have hs : Tendsto s l (𝓝 t) := by simpa using hr.const_mul t
  have hfr (m : ℕ) : Measurable fun x : ℝ => Int.fract ((m:ℝ) * x) :=
    measurable_fract.comp (measurable_id.const_mul _)
  have hpm (t : ℝ) (m : ℕ) : Measurable fun x : ℝ => phase a t (Int.fract ((m:ℝ) * x)) :=
    (phase_measurable_right a t).comp (hfr m)
  let P (i : ι) (x : ℝ) := f x ^ 2 * phase a t (Int.fract (m i * x)) * phase a t (Int.fract (m' i * x))
  let Q (i : ι) (x : ℝ) := f x ^ 2 * phase a t (Int.fract (m i * x)) *
    phase a (s i) (Int.fract (m' i * x))
  have hf2 (x : ℝ) : |f x ^ 2| ≤ F * F := by
    rw [pow_two, abs_mul]; exact mul_le_mul (hf.bdd x) (hf.bdd x) (abs_nonneg _) hF
  have hSm (i : ι) : Measurable fun x => stripF K a f (m i) (m' i) t x :=
    (stripF_measurable hf (m i) (m' i)).comp measurable_prodMk_left
  have hPm (i : ι) : Measurable (P i) := ((hf.meas.pow_const 2).mul (hpm t _)).mul (hpm t _)
  have hQm (i : ι) : Measurable (Q i) := ((hf.meas.pow_const 2).mul (hpm t _)).mul (hpm _ _)
  have hPb (i x) : |P i x| ≤ F * F * B * B := by
    simp only [P, abs_mul (_ * _), abs_mul (f x ^ 2)]
    gcongr <;> first | exact hf2 x | exact phase_le ha _ _
  have hQb (i x) : |Q i x| ≤ F * F * B * B := by
    simp only [Q, abs_mul (_ * _), abs_mul (f x ^ 2)]
    gcongr <;> first | exact hf2 x | exact phase_le ha _ _
  have hii {g : ℝ → ℝ} {C : ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
      IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_const (c := C)).mono_fun hg.aestronglyMeasurable
      (.of_forall fun x => (hb x).trans (le_abs_self C))
  have hSb := stripF_le (t := t) ha hf
  -- replace the kernels by phases
  have h1 : Tendsto (fun i => ∫ x in (0:ℝ)..1, (stripF K a f (m i) (m' i) t x - Q i x)) l (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun i x => stripF K a f (m i) (m' i) t x - Q i x) (f := fun _ => (0:ℝ)) (μ := volume)
      (a := 0) (b := 1) (l := l) (fun _ => B * B * F * F + F * F * B * B) ?_ ?_ (by simp) ?_
    · simpa using this
    · exact .of_forall fun i => ((hSm i).sub (hQm i)).aestronglyMeasurable
    · exact .of_forall fun i => .of_forall fun x _ =>
        (abs_sub _ _).trans (add_le_add (hSb _ _ _) (hQb _ _))
    · have hne : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with x hx1 hx
      rw [uIoc_of_le zero_le_one] at hx
      have hx0 := hx.1
      have hx1 : x < 1 := hx.2.lt_of_ne hx1
      have c1 : Tendsto (fun i => (m i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm
      have c2 : Tendsto (fun i => (m' i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm'
      have c3 : ContinuousAt f x := hc.continuousAt (Icc_mem_nhds hx0 hx1)
      have c4 : Tendsto (fun i => x + t / m i) l (𝓝 x) := by
        simpa using (c1.const_div_atTop t).const_add x
      have c5 : Tendsto (fun i => B * B * F * |f (x + t / m i) - f x|) l (𝓝 0) := by
        simpa using (((c3.tendsto.comp c4).sub_const (f x)).abs).const_mul (B * B * F)
      refine squeeze_zero_norm' ?_ c5
      filter_upwards [c1.eventually_ge_atTop (K / x), c2.eventually_ge_atTop (K / x),
        c1.eventually_gt_atTop (K / (1 - x)), c2.eventually_gt_atTop (K / (1 - x)),
        c1.eventually_ge_atTop (|t| / x), c2.eventually_ge_atTop ((|t| + 1) / x),
        hs.eventually (Metric.ball_mem_nhds t one_pos), c1.eventually_gt_atTop 0]
        with i e1 e2 e3 e4 e5 e6 e7 e8
      rw [div_le_iff₀ hx0] at e1 e2 e5 e6
      rw [div_lt_iff₀ (by linarith)] at e3 e4
      have e7' : |s i - t| < 1 := e7
      have k1 := ker_eq_phase (a := a) (y := x + t / m i) (s := t) e1 (by linarith)
        (by linarith [neg_abs_le t]) (by field_simp)
      have k2 := ker_eq_phase (a := a) (y := x + t / m i) (s := s i) e2 (by linarith)
        (by linarith [neg_abs_le t, (abs_lt.mp e7').1]) (by simp only [s]; ring)
      rw [stripF, k1, k2]
      rw [show phase a t (Int.fract (m i * x)) * phase a (s i) (Int.fract (m' i * x)) * f x *
        f (x + t / m i) - Q i x = phase a t (Int.fract (m i * x)) *
          phase a (s i) (Int.fract (m' i * x)) * f x * (f (x + t / m i) - f x) from by
          simp only [Q]; ring, norm_mul, norm_mul, norm_mul]
      gcongr
      · exact phase_le ha _ _
      · exact phase_le ha _ _
      · exact hf.bdd x
      · rfl
  -- continuity in t
  have h2 : Tendsto (fun i => ∫ x in (0:ℝ)..1, (Q i x - P i x)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => F * F * B *
      ∫ θ in (0:ℝ)..1, |phase a (s i) θ - phase a t θ|) ?_ (by
        simpa using (phase_mean ha hs).const_mul (F * F * B))
    filter_upwards [hm'.eventually_ge_atTop 1] with i hi
    have hmd : Measurable fun θ => |phase a (s i) θ - phase a t θ| :=
      ((phase_measurable_right a _).sub (phase_measurable_right a _)).abs
    have e := integral_fract (m := (m' i : ℤ)) (by omega) hmd
    simp only [Int.cast_natCast] at e
    rw [← e, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun x _ => ?_) ?_
    · rw [← mul_sub, norm_mul, norm_mul]
      gcongr
      · exact hf2 x
      · exact phase_le ha _ _
      · rfl
    · refine (hii (C := 2 * B) (hmd.comp (hfr _)) fun x => ?_).const_mul _
      rw [Function.comp, abs_abs]
      have b1 := phase_le ha (s i) (Int.fract (m' i * x))
      have b2 := phase_le ha t (Int.fract (m' i * x))
      exact (abs_sub _ _).trans (by linarith)
  have h3 := (h1.add h2).add h
  rw [zero_add, zero_add] at h3
  refine h3.congr fun i => ?_
  rw [← intervalIntegral.integral_add, ← intervalIntegral.integral_add]
  · exact intervalIntegral.integral_congr fun x _ => by simp only [P]; ring
  · exact ((hii (hSm i) (hSb _ _)).sub (hii (hQm i) (hQb i))).add ((hii (hQm i) (hQb i)).sub (hii (hPm i) (hPb i)))
  · exact hii (hPm i) (hPb i)
  · exact (hii (hSm i) (hSb _ _)).sub (hii (hQm i) (hQb i))
  · exact (hii (hQm i) (hQb i)).sub (hii (hPm i) (hPb i))

end OracleCount.RegularSecond.Noise
