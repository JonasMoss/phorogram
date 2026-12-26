module

public import TwoNormal.PinCalculus
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Pinning a Brownian bridge at the midpoint raises the variance of its local time

Let `x = |B(1/2)|` for a Brownian bridge `B`, with density `midDensity`. The local time of `B` at
zero is a sum of two halves. Given `x` they are independent, with mean `halfMean x` and second
moment `halfSecond x`. If `x < a` then `x` is replaced by `0`. The new local time has mean
`pinFirst a` and second moment `pinSecond a`.

For `a = 0` nothing changes, and the variance is `2 - π/2` (`pin_zero_variance`). For every `a > 0`
it is greater (`pin_variance`), and the same holds for a random `a` that does not vanish almost
surely (`pin_variance_random`, `pin_variance_mixture`).

The proof takes no derivative in `a`. Let `w` be half the gain in the mean, `q` half the gain in
the second moment, and `m₀ = √(π/2)`. The variance grows by `2 q - 4 m₀ w - 4 w ^ 2`. The ratio of
the two integrands decreases in `x` (`gain_ratio`), so `q / w` on `(0, a)` is at least its value on
`(0, ∞)`. With all paths pinned the variance is again `2 - π/2`, so that value is `2 m₀ + 2 w'`,
where `w' > w` is the value of `w` on `(0, ∞)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal

/-! ### Integrals over the midpoint -/

theorem midDensity_pos (x : ℝ) : 0 < midDensity x := by unfold midDensity; positivity

theorem integrable_midDensity : Integrable midDensity :=
  (integrable_exp_neg_mul_sq two_pos).const_mul _

theorem integral_midDensity : ∫ x in Ioi (0 : ℝ), midDensity x = 1 := by
  simp only [midDensity]
  rw [integral_const_mul, integral_gaussian_Ioi, show 2 * √(2 / Real.pi) * (√(Real.pi / 2) / 2) =
    √(2 / Real.pi) * √(Real.pi / 2) by ring, ← Real.sqrt_mul (by positivity)]
  rw [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp, Real.sqrt_one]

/-- A bounded factor keeps the density integrable. -/
theorem integrableOn_mul_mid {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ x, 0 < x → |f x| ≤ C) : IntegrableOn (fun x => f x * midDensity x) (Ioi 0) :=
  integrable_midDensity.integrableOn.bdd_mul hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hC x hx)

theorem halfMean_abs {x : ℝ} (hx : 0 ≤ x) : |halfMean x| ≤ halfMean 0 := by
  rw [abs_of_nonneg (halfMean_nonneg x)]; exact halfMean_antitone hx

theorem halfSecond_abs {x : ℝ} (hx : 0 ≤ x) : |halfSecond x| ≤ 1 := by
  rw [abs_of_nonneg (halfSecond_nonneg x), halfSecond_eq]
  nlinarith [mul_nonneg hx (halfMean_nonneg x)]

theorem tendsto_gaussTail : Tendsto gaussTail atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun x => ?_) ((eventually_ge_atTop 0).mono fun x hx => ?_)
    (by simpa only [zero_mul] using tendsto_gauss.mul_const (halfMean 0))
  · exact integral_nonneg fun _ => (Real.exp_pos _).le
  · rw [gaussTail_eq]
    exact mul_le_mul_of_nonneg_left (halfMean_antitone hx) (Real.exp_pos _).le

theorem tendsto_mul_gaussTail : Tendsto (fun x => x * gaussTail x ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun x hx => ?_)
    ((eventually_ge_atTop 0).mono fun x hx => ?_)
    (by simpa only [zero_mul] using tendsto_gauss.mul tendsto_gaussTail)
  · positivity
  · have h1 := halfSecond_nonneg x
    rw [halfSecond_eq] at h1
    have h2 : 0 ≤ gaussTail x := integral_nonneg fun _ => (Real.exp_pos _).le
    have h3 := mul_nonneg (Real.exp_pos (-x ^ 2)).le h2
    have h4 : x * gaussTail x ^ 2 = x * halfMean x * (Real.exp (-x ^ 2) * gaussTail x) := by
      rw [sq]; nth_rw 1 [gaussTail_eq]; ring
    rw [h4]; nlinarith [mul_nonneg h3 (by linarith : 0 ≤ 1 - 2 * x * halfMean x)]

theorem halfMean_mul_mid (x : ℝ) :
    halfMean x * midDensity x = 2 * √(2 / Real.pi) * (Real.exp (-x ^ 2) * gaussTail x) := by
  have : Real.exp (x ^ 2) * Real.exp (-2 * x ^ 2) = Real.exp (-x ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [halfMean_eq, midDensity, ← this]; ring

theorem halfMean_sq_mul_mid (x : ℝ) :
    halfMean x ^ 2 * midDensity x = 2 * √(2 / Real.pi) * gaussTail x ^ 2 := by
  linear_combination halfMean x * halfMean_mul_mid x -
    2 * √(2 / Real.pi) * gaussTail x * gaussTail_eq x

theorem integrable_first : IntegrableOn (fun x => 2 * halfMean x * midDensity x) (Ioi 0) :=
  integrableOn_mul_mid (C := 2 * halfMean 0) (continuous_halfMean.measurable.const_mul 2)
    fun x hx => by
      rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (halfMean_abs hx.le) two_pos.le

/-- Without pinning the mean is `√(π/2)`. -/
theorem integral_first : ∫ x in Ioi (0 : ℝ), 2 * halfMean x * midDensity x = √(Real.pi / 2) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (f := fun x => -(2 * √(2 / Real.pi)) * gaussTail x ^ 2)
    (f' := fun x => 2 * halfMean x * midDensity x)
    (fun x _ => by
      convert ((hasDerivAt_gaussTail x).pow 2).const_mul (-(2 * √(2 / Real.pi))) using 1
      rw [mul_assoc, halfMean_mul_mid]; simp; ring) integrable_first
    (by simpa using (tendsto_gaussTail.pow 2).const_mul (-(2 * √(2 / Real.pi))))
  have h0 : gaussTail 0 = √Real.pi / 2 := by simp [gaussTail_eq, halfMean_zero]
  have e : (√(2 / Real.pi) * (Real.pi / 2)) ^ 2 = Real.pi / 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [h, h0, div_pow, Real.sq_sqrt Real.pi_pos.le]
  calc _ = √(2 / Real.pi) * (Real.pi / 2) := by ring
    _ = √((√(2 / Real.pi) * (Real.pi / 2)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ = _ := by rw [e]

theorem integrable_second :
    IntegrableOn (fun x => (2 * halfSecond x + 2 * halfMean x ^ 2) * midDensity x) (Ioi 0) := by
  have h1 := continuous_halfMean
  have h2 := continuous_halfSecond
  refine integrableOn_mul_mid (C := 2 + 2 * halfMean 0 ^ 2) (by fun_prop) fun x hx => ?_
  have h3 := halfMean_antitone hx.le
  have h4 := (abs_le.1 (halfSecond_abs hx.le)).2
  rw [abs_of_nonneg (by have := halfSecond_nonneg x; positivity)]
  nlinarith [halfMean_nonneg x]

/-- Without pinning the second moment is `2`. After the density itself is taken off, the integrand
is the derivative of a multiple of `x * gaussTail x ^ 2`. -/
theorem integral_second :
    ∫ x in Ioi (0 : ℝ), (2 * halfSecond x + 2 * halfMean x ^ 2) * midDensity x = 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (f := fun x => 4 * √(2 / Real.pi) * (x * gaussTail x ^ 2))
    (f' := fun x => (2 * halfSecond x + 2 * halfMean x ^ 2) * midDensity x - 2 * midDensity x)
    (fun x _ => by
      refine (((hasDerivAt_id' x).fun_mul ((hasDerivAt_gaussTail x).fun_pow 2)).const_mul
        (4 * √(2 / Real.pi))).congr_deriv ?_
      have e1 := halfMean_mul_mid x
      have e2 := halfMean_sq_mul_mid x
      rw [halfSecond_eq]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linear_combination 4 * x * e1 - 2 * e2)
    (integrable_second.sub (integrable_midDensity.integrableOn.const_mul 2))
    (by simpa using tendsto_mul_gaussTail.const_mul (4 * √(2 / Real.pi)))
  rw [integral_sub integrable_second (integrable_midDensity.integrableOn.const_mul 2),
    integral_const_mul, integral_midDensity] at h
  simp only [zero_mul, mul_zero] at h
  linarith

/-- With all paths pinned the mean is `√π`. -/
theorem integral_first_pinned :
    ∫ x in Ioi (0 : ℝ), 2 * halfMean 0 * midDensity x = √Real.pi := by
  rw [integral_const_mul, integral_midDensity, halfMean_zero]; ring

/-- With all paths pinned the second moment is `2 + π/2`. -/
theorem integral_second_pinned :
    ∫ x in Ioi (0 : ℝ), (2 * halfSecond 0 + 2 * halfMean 0 ^ 2) * midDensity x =
      2 + Real.pi / 2 := by
  rw [integral_const_mul, integral_midDensity, halfMean_zero, halfSecond_zero, div_pow,
    Real.sq_sqrt Real.pi_pos.le]
  ring

/-! ### The variance for a fixed threshold -/

theorem continuous_gainMean : Continuous gainMean := continuous_const.sub continuous_halfMean

theorem continuous_gainSecond : Continuous gainSecond :=
  (continuous_const.sub continuous_halfSecond).add
    (continuous_const.sub (continuous_halfMean.pow 2))

theorem integrable_gainMean : IntegrableOn (fun x => gainMean x * midDensity x) (Ioi 0) := by
  refine ((integrable_midDensity.integrableOn.const_mul (halfMean 0)).sub
    (integrable_first.div_const 2)).congr (.of_forall fun x => ?_)
  simp only [Pi.sub_apply, gainMean]; ring

theorem integrable_gainSecond : IntegrableOn (fun x => gainSecond x * midDensity x) (Ioi 0) := by
  refine ((integrable_midDensity.integrableOn.const_mul (halfSecond 0 + halfMean 0 ^ 2)).sub
    (integrable_second.div_const 2)).congr (.of_forall fun x => ?_)
  simp only [Pi.sub_apply, gainSecond]; ring

theorem integral_gainMean :
    ∫ x in Ioi (0 : ℝ), gainMean x * midDensity x = (√Real.pi - √(Real.pi / 2)) / 2 := by
  have e (x : ℝ) : gainMean x * midDensity x =
      halfMean 0 * midDensity x - 2 * halfMean x * midDensity x / 2 := by rw [gainMean]; ring
  simp only [e]
  rw [integral_sub (integrable_midDensity.integrableOn.const_mul _) (integrable_first.div_const 2),
    integral_const_mul, integral_div, integral_midDensity, integral_first, halfMean_zero]
  ring

theorem integral_gainSecond :
    ∫ x in Ioi (0 : ℝ), gainSecond x * midDensity x = Real.pi / 4 := by
  have e (x : ℝ) : gainSecond x * midDensity x = (halfSecond 0 + halfMean 0 ^ 2) * midDensity x -
      (2 * halfSecond x + 2 * halfMean x ^ 2) * midDensity x / 2 := by rw [gainSecond]; ring
  simp only [e]
  rw [integral_sub (integrable_midDensity.integrableOn.const_mul _)
    (integrable_second.div_const 2), integral_const_mul, integral_div, integral_midDensity,
    integral_second, halfMean_zero, halfSecond_zero, div_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

theorem Ioo_eq_Ioi_inter (a : ℝ) : Ioo 0 a = Ioi 0 ∩ Iio a := rfl

/-- Pinning adds the gain of the mean on `(0, a)`. -/
theorem pinFirst_eq (a : ℝ) :
    pinFirst a = √(Real.pi / 2) + 2 * ∫ x in Ioo 0 a, gainMean x * midDensity x := by
  rw [← integral_first, ← integral_const_mul, Ioo_eq_Ioi_inter,
    ← setIntegral_indicator measurableSet_Iio, ← integral_add integrable_first
      ((integrable_gainMean.const_mul 2).indicator measurableSet_Iio)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : x < a <;> simp [pin, indicator, h, gainMean]; ring

/-- Pinning adds the gain of the second moment on `(0, a)`. -/
theorem pinSecond_eq (a : ℝ) :
    pinSecond a = 2 + 2 * ∫ x in Ioo 0 a, gainSecond x * midDensity x := by
  conv_rhs => enter [1]; rw [← integral_second]
  rw [← integral_const_mul, Ioo_eq_Ioi_inter,
    ← setIntegral_indicator measurableSet_Iio, ← integral_add integrable_second
      ((integrable_gainSecond.const_mul 2).indicator measurableSet_Iio)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : x < a <;> simp [pin, indicator, h, gainSecond]; ring

theorem pinFirst_of_nonpos {a : ℝ} (ha : a ≤ 0) : pinFirst a = √(Real.pi / 2) := by
  simp [pinFirst_eq, Ioo_eq_empty_of_le ha]

theorem pinSecond_of_nonpos {a : ℝ} (ha : a ≤ 0) : pinSecond a = 2 := by
  simp [pinSecond_eq, Ioo_eq_empty_of_le ha]

/-- Without pinning the variance is that of a Rayleigh variable. -/
theorem pin_variance_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    pinSecond a - pinFirst a ^ 2 = 2 - Real.pi / 2 := by
  rw [pinFirst_of_nonpos ha, pinSecond_of_nonpos ha, Real.sq_sqrt (by positivity)]

theorem pin_zero_variance : pinSecond 0 - pinFirst 0 ^ 2 = 2 - Real.pi / 2 :=
  pin_variance_of_nonpos le_rfl

/-- **Pinning raises the variance.** -/
theorem pin_variance {a : ℝ} (ha : 0 < a) :
    2 - Real.pi / 2 < pinSecond a - pinFirst a ^ 2 := by
  have hU : Ioi (0 : ℝ) = Ioo 0 a ∪ Ici a := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]; grind
  have hX : Ioo 0 a ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
  have hY : Ici a ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans_le hx
  have hd : Disjoint (Ioo 0 a) (Ici a) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_lt.2 hx')
  have hw := integral_gainMean
  have hq := integral_gainSecond
  rw [hU, setIntegral_union hd measurableSet_Ici (integrable_gainMean.mono_set hX)
    (integrable_gainMean.mono_set hY)] at hw
  rw [hU, setIntegral_union hd measurableSet_Ici (integrable_gainSecond.mono_set hX)
    (integrable_gainSecond.mono_set hY)] at hq
  have pos {S : Set ℝ} (hS : S ⊆ Ioi 0) (hm : MeasurableSet S) (h0 : volume S ≠ 0) :
      0 < ∫ x in S, gainMean x * midDensity x := by
    have hp (x : ℝ) (hx : x ∈ S) := mul_pos (gainMean_pos (hS hx)) (midDensity_pos x)
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem hm).mono fun x hx => (hp x hx).le) (integrable_gainMean.mono_set hS)]
    exact (pos_iff_ne_zero.2 h0).trans_le (measure_mono fun x hx => ⟨(hp x hx).ne', hx⟩)
  have w1 := pos hX measurableSet_Ioo (by simpa using ha)
  have w2 := pos hY measurableSet_Ici (by simp)
  have hg := gainMean_pos ha
  set k := gainSecond a / gainMean a
  have hk : k * gainMean a = gainSecond a := div_mul_cancel₀ _ hg.ne'
  have q1 : k * ∫ x in Ioo 0 a, gainMean x * midDensity x ≤
      ∫ x in Ioo 0 a, gainSecond x * midDensity x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((integrable_gainMean.mono_set hX).const_mul k)
      (integrable_gainSecond.mono_set hX) measurableSet_Ioo fun x hx => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (midDensity_pos x).le
    refine le_of_mul_le_mul_right ?_ hg
    linarith [gain_ratio hx.1 hx.2.le, congrArg (· * gainMean x) hk]
  have q2 : ∫ x in Ici a, gainSecond x * midDensity x ≤
      k * ∫ x in Ici a, gainMean x * midDensity x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_gainSecond.mono_set hY)
      ((integrable_gainMean.mono_set hY).const_mul k) measurableSet_Ici fun x hx => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (midDensity_pos x).le
    refine le_of_mul_le_mul_right ?_ hg
    linarith [gain_ratio ha hx, congrArg (· * gainMean x) hk]
  rw [pinFirst_eq, pinSecond_eq]
  generalize ∫ x in Ioo 0 a, gainMean x * midDensity x = w at *
  generalize ∫ x in Ici a, gainMean x * midDensity x = w' at *
  generalize ∫ x in Ioo 0 a, gainSecond x * midDensity x = q at *
  generalize ∫ x in Ici a, gainSecond x * midDensity x = q' at *
  have m2 : √(Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
  have n2 : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  generalize √(Real.pi / 2) = m at *
  have hs : q + q' = (w + w') * (2 * m + 2 * (w + w')) := by
    have : √Real.pi = m + 2 * (w + w') := by linarith
    rw [this] at n2; rw [hq]; linarith
  have h1 : (q + q') * w ≤ q * (w + w') := by
    nlinarith [mul_le_mul_of_nonneg_right q1 w2.le, mul_le_mul_of_nonneg_right q2 w1.le]
  have h2 : w * (2 * m + 2 * (w + w')) ≤ q := by
    refine le_of_mul_le_mul_right ?_ (add_pos w1 w2)
    calc _ = (q + q') * w := by rw [hs]; ring
      _ ≤ _ := h1
  nlinarith [mul_pos w1 w2]

theorem pin_variance_ge (a : ℝ) : 2 - Real.pi / 2 ≤ pinSecond a - pinFirst a ^ 2 := by
  rcases le_or_gt a 0 with h | h
  · exact (pin_variance_of_nonpos h).ge
  · exact (pin_variance h).le

/-! ### A random threshold -/

theorem gainSecond_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ gainSecond x := by
  have h1 := halfMean_antitone hx.le
  have h2 := halfMean_nonneg x
  rw [gainSecond, halfSecond_eq x, halfSecond_zero]
  nlinarith [mul_nonneg hx.le h2]

theorem pinFirst_bounds (a : ℝ) : 0 ≤ pinFirst a ∧ pinFirst a ≤ √Real.pi := by
  have h0 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ gainMean x * midDensity x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_nonneg (gainMean_pos hx).le (midDensity_pos x).le
  have h1 := setIntegral_mono_set integrable_gainMean h0
    (Eventually.of_forall fun x (hx : x ∈ Ioo 0 a) => hx.1)
  rw [integral_gainMean] at h1
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun x _ => ?_, by rw [pinFirst_eq]; linarith⟩
  have := halfMean_nonneg (pin a x)
  have := midDensity_pos x
  positivity

theorem pinSecond_bounds (a : ℝ) : 0 ≤ pinSecond a ∧ pinSecond a ≤ 2 + Real.pi / 2 := by
  have h0 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ gainSecond x * midDensity x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_nonneg (gainSecond_nonneg hx) (midDensity_pos x).le
  have h1 := setIntegral_mono_set integrable_gainSecond h0
    (Eventually.of_forall fun x (hx : x ∈ Ioo 0 a) => hx.1)
  rw [integral_gainSecond] at h1
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun x _ => ?_, by rw [pinSecond_eq]; linarith⟩
  have := halfSecond_nonneg (pin a x)
  have := midDensity_pos x
  positivity

theorem pinFirst_mono : Monotone pinFirst := fun a b hab => by
  rw [pinFirst_eq, pinFirst_eq]
  have := setIntegral_mono_set (integrable_gainMean.mono_set fun x (hx : x ∈ Ioo 0 b) => hx.1)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      mul_nonneg (gainMean_pos hx.1).le (midDensity_pos x).le)
    (.of_forall fun x (hx : x ∈ Ioo 0 a) => ⟨hx.1, hx.2.trans_le hab⟩)
  linarith

theorem pinSecond_mono : Monotone pinSecond := fun a b hab => by
  rw [pinSecond_eq, pinSecond_eq]
  have := setIntegral_mono_set (integrable_gainSecond.mono_set fun x (hx : x ∈ Ioo 0 b) => hx.1)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      mul_nonneg (gainSecond_nonneg hx.1) (midDensity_pos x).le)
    (.of_forall fun x (hx : x ∈ Ioo 0 a) => ⟨hx.1, hx.2.trans_le hab⟩)
  linarith

/-- **Pinning with a random threshold `a` raises the variance** if `a > 0` with positive
probability. The threshold needs no moments. -/
theorem pin_variance_random {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {a : Ω → ℝ} (ha : Measurable a) (hpos : P {ω | 0 < a ω} ≠ 0) :
    2 - Real.pi / 2 < ∫ ω, pinSecond (a ω) ∂P - (∫ ω, pinFirst (a ω) ∂P) ^ 2 := by
  have m1 : MemLp (fun ω => pinFirst (a ω)) 2 P :=
    MemLp.of_bound (pinFirst_mono.measurable.comp ha).aestronglyMeasurable (√Real.pi)
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (pinFirst_bounds _).1]; exact (pinFirst_bounds _).2)
  have i2 : Integrable (fun ω => pinSecond (a ω)) P :=
    Integrable.of_bound (pinSecond_mono.measurable.comp ha).aestronglyMeasurable
      (2 + Real.pi / 2) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (pinSecond_bounds _).1]; exact (pinSecond_bounds _).2)
  have hv := variance_nonneg (fun ω => pinFirst (a ω)) P
  rw [variance_eq_sub m1] at hv
  have hi : Integrable (fun ω => pinSecond (a ω) - pinFirst (a ω) ^ 2 - (2 - Real.pi / 2)) P :=
    (i2.sub m1.integrable_sq).sub (integrable_const _)
  have h : 0 < ∫ ω, (pinSecond (a ω) - pinFirst (a ω) ^ 2 - (2 - Real.pi / 2)) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => sub_nonneg.2 (pin_variance_ge _)) hi]
    exact (pos_iff_ne_zero.2 hpos).trans_le
      (measure_mono fun ω hω => (sub_pos.2 (pin_variance hω)).ne')
  rw [integral_sub (f := fun ω => pinSecond (a ω) - pinFirst (a ω) ^ 2)
    (i2.sub m1.integrable_sq) (integrable_const _), integral_sub i2 m1.integrable_sq] at h
  simp only [Pi.pow_apply, integral_const, probReal_univ, one_smul] at h hv
  linarith

/-- The same for the threshold `√τ / 2`, where `τ` has the law `ν`. -/
theorem pin_variance_mixture (ν : Measure ℝ) [IsProbabilityMeasure ν] (hpos : 0 < ν (Ioi 0)) :
    2 - Real.pi / 2 < ∫ t, pinSecond (√t / 2) ∂ν - (∫ t, pinFirst (√t / 2) ∂ν) ^ 2 :=
  pin_variance_random ν (by fun_prop) (by simpa [← Ioi_def] using hpos.ne')

end TwoNormal
