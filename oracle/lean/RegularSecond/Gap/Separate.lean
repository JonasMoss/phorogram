module

public import RegularSecond.Gap.Phase

/-! # Different numbers of bins give losses that are not too close

`quadJ f m m - quadJ f m m'` is bounded below for all $m\ne m'$ with $|m-m'|\le\eta m'$. Only a
piece where f is bounded below is used, no limit and no modulus. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap
open Noise

variable {f f' : ℝ → ℝ} {F : ℝ} {m m' : ℕ}

theorem exists_block (hf : UnitH1 f f') : ∃ a > (0:ℝ), ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
    ∀ x ∈ Icc u v, a ≤ f x := by
  obtain ⟨c, hc, h0⟩ : ∃ c ∈ Icc (0:ℝ) 1, 0 < f c := by
    by_contra h
    push Not at h
    have h1 : ∫ x in (0:ℝ)..1, f x ≤ ∫ x in (0:ℝ)..1, (0:ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one hf.integrable.intervalIntegrable (by simp) h
    rw [hf.mass] at h1; simp at h1; linarith
  obtain ⟨r, hr, h⟩ := Metric.continuousOn_iff.1 hf.continuousOn c hc (f c / 2) (by linarith)
  refine ⟨f c / 2, by linarith, max 0 (c - r / 2), min 1 (c + r / 2), le_max_left _ _, ?_,
    min_le_left _ _, fun x hx => ?_⟩
  · refine max_lt (lt_min one_pos (by linarith [hc.1])) (lt_min ?_ (by linarith))
    linarith [hc.2]
  · have h1 := (le_max_left _ _).trans hx.1
    have h2 := (le_max_right _ _).trans hx.1
    have h3 := hx.2.trans (min_le_left _ _)
    have h4 := hx.2.trans (min_le_right _ _)
    have := h x ⟨h1, h3⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]

/-- The mass that x shares with its neighbours in both grids. -/
def inner (f : ℝ → ℝ) (m m' : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, same m x y * same m' x y * f x * f y

theorem quadJ_loss (f : ℝ → ℝ) (m m' : ℕ) :
    quadJ 0 lossWeights f m m' = m * ∫ x in (0:ℝ)..1, inner f m m' x := by
  simp only [quadJ, ker_loss, inner]

theorem integrand_bound (hf : Flat f F) (m m' : ℕ) (x y : ℝ) :
    ‖same m x y * same m' x y * f x * f y‖ ≤ F * F := by
  have hF := hf.F_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (same_nonneg _ _ _),
    abs_of_nonneg (same_nonneg _ _ _)]
  calc _ ≤ 1 * 1 * F * F := by
        gcongr
        exacts [same_nonneg _ _ _,
          same_le _ _ _, same_le _ _ _, hf.bdd x, hf.bdd y]
    _ = _ := by ring

theorem integrand_measurable (hf : Flat f F) (m m' : ℕ) :
    Measurable fun z : ℝ × ℝ => same m z.1 z.2 * same m' z.1 z.2 * f z.1 * f z.2 :=
  (((measurable_same m).mul (measurable_same m')).mul (hf.meas.comp measurable_fst)).mul
    (hf.meas.comp measurable_snd)

theorem integrand_integrable (hf : Flat f F) (m m' : ℕ) (x : ℝ) :
    IntervalIntegrable (fun y => same m x y * same m' x y * f x * f y) volume 0 1 :=
  (intervalIntegrable_const (c := F * F)).mono_fun
    ((integrand_measurable hf m m').comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (.of_forall fun y => (integrand_bound hf m m' x y).trans (le_abs_self _))

theorem inner_integrable (hf : Flat f F) (m m' : ℕ) :
    IntervalIntegrable (inner f m m') volume 0 1 := by
  have hs : StronglyMeasurable (inner f m m') := by
    have : inner f m m' = fun x => ∫ y in Ioc (0:ℝ) 1, same m x y * same m' x y * f x * f y := by
      ext x; exact intervalIntegral.integral_of_le zero_le_one
    rw [this]
    exact (integrand_measurable hf m m').stronglyMeasurable.integral_prod_right
  refine (intervalIntegrable_const (c := F * F)).mono_fun hs.aestronglyMeasurable
    (.of_forall fun x => ?_)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun y => same m x y * same m' x y * f x * f y) (C := F * F)
    fun y _ => integrand_bound hf m m' x y
  simp only [sub_zero, abs_one, mul_one] at this
  exact this.trans (le_abs_self _)

theorem inner_mono (hf : Flat f F) (h0 : ∀ x, 0 ≤ f x) (m m' : ℕ) (x : ℝ) :
    inner f m m' x ≤ inner f m m x := by
  refine intervalIntegral.integral_mono_on zero_le_one (integrand_integrable hf _ _ x)
    (integrand_integrable hf _ _ x) fun y _ => ?_
  have h1 := h0 x
  have h2 := h0 y
  have : same m x y * same m' x y ≤ same m x y * same m x y := by
    have h3 : same m x y * same m x y = same m x y := by unfold same; split_ifs <;> norm_num
    rw [h3]; exact mul_le_of_le_one_right (same_nonneg _ _ _) (same_le _ _ _)
  gcongr

/-- One point where f is bounded below nearby. -/
theorem inner_gap (hf : Flat f F) (h0 : ∀ x, 0 ≤ f x) (hm : 0 < m) (hm' : 0 < m') {a x : ℝ}
    (ha : 0 < a) (hx : x ∈ Ioo (0:ℝ) 1)
    (hn : ∀ y, |y - x| < 1 / m → y ∈ Ioc (0:ℝ) 1 ∧ a ≤ f y) :
    a ^ 2 * (|Int.fract (m * x) - Int.fract (m' * x)| - |1 - (m:ℝ) / m'|) ≤
      m * (inner f m m x - inner f m m' x) := by
  have h1 : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨b, c, hJ, hlen⟩ := exists_piece hm hm' hx.1.le
  rcases le_or_gt c b with hbc | hbc
  · have h2 : (m:ℝ) * (c - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)
    have h3 := inner_mono hf h0 m m' x
    have h4 : 0 ≤ (m:ℝ) * (inner f m m x - inner f m m' x) := mul_nonneg h1.le (by linarith)
    nlinarith [sq_nonneg a]
  have hsub : Ioo b c ⊆ Ioc (0:ℝ) 1 := fun y hy => (hn y (hJ y hy).1).1
  have hax : a ≤ f x := (hn x (by simpa using hm)).2
  have key : a ^ 2 * (c - b) ≤ inner f m m x - inner f m m' x := by
    have i1 := integrand_integrable hf m m x
    have i2 := integrand_integrable hf m m' x
    rw [inner, inner, ← intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_of_le zero_le_one]
    have i3 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (i1.sub i2))
    have hpt (y : ℝ) : same m x y * same m x y * f x * f y - same m x y * same m' x y * f x * f y =
        same m x y * (1 - same m' x y) * (f x * f y) := by
      have h3 : same m x y * same m x y = same m x y := by unfold same; split_ifs <;> norm_num
      rw [h3]; ring
    calc a ^ 2 * (c - b) = ∫ _ in Ioo b c, a ^ 2 := by
          simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hbc.le), mul_comm]
      _ ≤ ∫ y in Ioo b c, (same m x y * same m x y * f x * f y -
            same m x y * same m' x y * f x * f y) := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) (i3.mono_set hsub)
            measurableSet_Ioo fun y hy => ?_
          obtain ⟨j1, j2, j3⟩ := hJ y hy
          have hay := (hn y j1).2
          rw [hpt, same, same, ite_eq_left j2, ite_eq_right j3]
          nlinarith
      _ ≤ _ := by
          refine setIntegral_mono_set i3 (.of_forall fun y => ?_) (ae_of_all _ fun y hy => hsub hy)
          simp only [Pi.zero_apply]
          rw [hpt]
          exact mul_nonneg (mul_nonneg (same_nonneg _ _ _) (by linarith [same_le m' x y]))
            (mul_nonneg (h0 _) (h0 _))
  calc _ ≤ a ^ 2 * (m * (c - b)) := by gcongr
    _ = m * (a ^ 2 * (c - b)) := by ring
    _ ≤ _ := by gcongr

/-- **Separation.** -/
theorem quadJ_gap (hf : UnitH1 f f') : ∃ c > (0:ℝ), ∃ η > (0:ℝ), ∃ m₁ : ℕ, ∀ m m' : ℕ, m₁ ≤ m →
    0 < m → 0 < m' → m ≠ m' → |1 - (m:ℝ) / m'| ≤ η →
    c ≤ quadJ 0 lossWeights f m m - quadJ 0 lossWeights f m m' := by
  obtain ⟨F, hF, hb⟩ := flat hf
  obtain ⟨a, ha, u, v, hu, huv, hv, hfa⟩ := exists_block hf
  set w := (v - u) / 4 with hw
  have hw0 : 0 < w := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / w)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hkw : 1 / (2 * (k:ℝ) + 1) ≤ w / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    rw [div_lt_iff₀ hw0] at hk; nlinarith
  set t := 1 / (4 * (k:ℝ)) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (1 / w)
  refine ⟨a ^ 2 * (t * w), by positivity, t * w / 2, by positivity, m₁,
    fun m m' hmm hm hm' hne hη => ?_⟩
  have h1 : (0:ℝ) < m := by exact_mod_cast hm
  have hmw : 1 / (m:ℝ) < w := by
    have h2 : (m₁:ℝ) ≤ m := by exact_mod_cast hmm
    rw [div_lt_iff₀ h1]
    rw [div_lt_iff₀ hw0] at hm₁
    nlinarith
  set κ : ℤ := (m':ℤ) - m with hκ
  have hκ0 : κ ≠ 0 := by rw [hκ]; omega
  let I : Set ℝ := Ioo (u + w) (v - w)
  let P : ℝ → ℝ := fun θ => t * (2 * θ - 1) ^ (2 * k)
  have hP : Measurable P := by fun_prop
  have iP : IntervalIntegrable (fun x : ℝ => P (Int.fract (κ * x))) volume 0 1 := by
    refine (intervalIntegrable_const (c := t)).mono_fun
      (hP.comp (measurable_fract.comp (measurable_id.const_mul _))).aestronglyMeasurable
      (.of_forall fun x => ?_)
    have c1 := Int.fract_nonneg ((κ:ℝ) * x)
    have c2 := (Int.fract_lt_one ((κ:ℝ) * x)).le
    simp only [P]
    rw [norm_mul, norm_pow, Real.norm_eq_abs (2 * _ - 1)]
    refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ?_)
    rw [abs_le]; constructor <;> linarith
  have iI : IntervalIntegrable (I.indicator fun _ => t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_const (by simp)).indicator measurableSet_Ioo
  have hpt (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      a ^ 2 * (I.indicator (fun _ => t) x - P (Int.fract (κ * x)) - t * w / 2) ≤
        m * (inner f m m x - inner f m m' x) := by
    have hP0 : 0 ≤ P (Int.fract (κ * x)) := by
      simp only [P]; rw [pow_mul]; positivity
    by_cases hxI : x ∈ I
    · obtain ⟨x1, x2⟩ := hxI
      rw [indicator_of_mem (show x ∈ I from ⟨x1, x2⟩)]
      refine le_trans ?_ (inner_gap hb hf.nonneg hm hm' ha
        ⟨by linarith, by linarith⟩ fun y hy => ?_)
      · gcongr
        have h3 := parabola hk1 (Int.fract ((κ:ℝ) * x))
        have h4 := phase_dist ((m:ℝ) * x) ((m':ℝ) * x)
        have h5 : (m':ℝ) * x - m * x = κ * x := by rw [hκ]; push_cast; ring
        rw [h5] at h4
        simp only [P]
        linarith
      · rw [abs_lt] at hy
        exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hfa y ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    · rw [indicator_of_notMem hxI]
      have h3 : 0 ≤ (m:ℝ) * (inner f m m x - inner f m m' x) :=
        mul_nonneg h1.le (sub_nonneg.2 (inner_mono hb hf.nonneg m m' x))
      have h4 : 0 < t * w := by positivity
      nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) hP0, mul_nonneg (sq_nonneg a) h4.le]
  have ii1 := inner_integrable hb m m
  have ii2 := inner_integrable hb m m'
  have h := intervalIntegral.integral_mono_on zero_le_one
    (((iI.sub iP).sub (intervalIntegrable_const (c := t * w / 2))).const_mul (a ^ 2))
    ((ii1.sub ii2).const_mul (m:ℝ)) hpt
  rw [quadJ_loss, quadJ_loss, ← mul_sub, ← intervalIntegral.integral_sub ii1 ii2,
    ← intervalIntegral.integral_const_mul]
  refine le_trans ?_ h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (iI.sub iP)
    intervalIntegrable_const, intervalIntegral.integral_sub iI iP, integral_fract hκ0 hP,
    intervalIntegral.integral_const_mul, parabola_integral]
  have h5 : ∫ x in (0:ℝ)..1, I.indicator (fun _ => t) x = t * (2 * w) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (show Ioo (u + w) (v - w) ⊆ Ioc 0 1 from
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    rw [hw]; ring
  rw [h5]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  gcongr
  have := mul_le_mul_of_nonneg_left hkw ht0.le
  linarith

end OracleCount.RegularSecond.Gap
