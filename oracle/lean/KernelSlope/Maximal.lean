module

public import KernelSlope.Risk
public import StringSlope.Maximal
public import Mathlib.MeasureTheory.Order.Group.Lattice

/-! # The bias of the slope for all small bandwidths at once

The mean slope of the kernel estimate is the integral of f' against a kernel that is at most `refKernel`. On [0,1]
the reflected kernel is at most (12/b) e^{-(x-t)²/(4b²)}, so the mean slope is at most a constant times
the maximal function of f' (`smooth_le_maxFn`), for every b ≤ 1. Splitting off a sine polynomial
gives `bias_sup`: the supremum over b ≤ β_n of |E g_b' - f'| tends to zero in L² if β_n → 0. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule StringSlope
variable {f v : ℝ → ℝ} {b β x t : ℝ} {k M : ℕ}

/-! ### The kernel on [0,1] -/

theorem gauss_split (hb : 0 < b) (z : ℝ) :
    gaussKernel b z = √2 * Real.exp (-z ^ 2 / (4 * b ^ 2)) * gaussKernel (√2 * b) z := by
  have h2 : √2 ≠ 0 := by positivity
  have hp : √(2 * Real.pi) ≠ 0 := by positivity
  have e : Real.exp (-(z / b) ^ 2 / 2) =
      Real.exp (-z ^ 2 / (4 * b ^ 2)) * Real.exp (-(z / (√2 * b)) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two]; field_simp; ring
  rw [gaussKernel, gaussKernel, e]; field_simp

theorem image_far (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (m : ℤ) :
    (x - t) ^ 2 ≤ (x - t - 2*m) ^ 2 ∧ (x - t) ^ 2 ≤ (x + t - 2*m) ^ 2 := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := ht
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    constructor <;> nlinarith
  · simp only [Int.cast_zero, mul_zero, sub_zero, le_refl, true_and]; nlinarith [mul_nonneg h1 h3]
  · have : (1:ℝ) ≤ m := by exact_mod_cast hm
    constructor <;> nlinarith

theorem weight_sum (hb : 0 < b) (hb1 : b ≤ √2) : Summable (weight b) ∧ ∑' k, weight b k ≤ 3 / b := by
  have hs : Summable (weight b) := by simpa using weight_summable hb 0
  obtain ⟨h1, h2⟩ := geo_sum hb
  have hp (k : ℕ) : weight b k ≤ 2 * Real.exp (-(Real.pi * k * b)) := by
    have h3 : Real.exp (1/2) ≤ 2 := by
      have : Real.exp (1/2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1/2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
    rw [weight, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (Real.pi * k * b - 1)]
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add, weight_zero]
  have h3 := (summable_nat_add_iff 1).2 h1
  have h4 : ∑' k : ℕ, weight b (k+1) ≤ 2 * (1 / (Real.pi * b)) := by
    refine (((summable_nat_add_iff 1).2 hs).tsum_le_tsum (fun k => hp (k+1)) (h3.mul_left _)).trans ?_
    rw [tsum_mul_left]; gcongr
  have h5 : 1 / (Real.pi * b) ≤ 1 / (3 * b) := by
    have := Real.pi_gt_three
    gcongr
  have h6 : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]
  have h7 : 1 + 2 * (1 / (3 * b)) ≤ 3 / b := by
    rw [le_div_iff₀ hb]; field_simp; linarith
  linarith

/-- **The reflected kernel on [0,1] is concentrated at the diagonal.** -/
theorem refKernel_le (hb : 0 < b) (hb1 : b ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    refKernel b x t ≤ 12 / b * Real.exp (-(x - t) ^ 2 / (4 * b ^ 2)) := by
  have h2 : 0 < √2 := by positivity
  have hB : 0 < √2 * b := by positivity
  have e1 (m : ℤ) : x - (t + 2*m) = x - t - 2*m := by ring
  have e2 (m : ℤ) : x - (-t + 2*m) = x + t - 2*m := by ring
  set E := Real.exp (-(x - t) ^ 2 / (4 * b ^ 2)) with hE
  have hg {z : ℝ} (hz : (x - t) ^ 2 ≤ z ^ 2) :
      gaussKernel b z ≤ √2 * E * gaussKernel (√2 * b) z := by
    rw [gauss_split hb]
    have := gaussKernel_nonneg hB.le z
    rw [hE]; gcongr
  have h3 : refKernel b x t ≤ √2 * E * refKernel (√2 * b) x t := by
    simp only [refKernel, e1, e2]
    rw [← tsum_mul_left]
    refine ((images_summable hb _).add (images_summable hb _)).tsum_le_tsum (fun m => ?_)
      (((images_summable hB _).add (images_summable hB _)).mul_left _)
    rw [mul_add]
    exact add_le_add (hg (image_far hx ht m).1) (hg (image_far hx ht m).2)
  obtain ⟨h4, h5⟩ := weight_sum hB (by nlinarith)
  have h6 : refKernel (√2 * b) x t ≤ 4 * (3 / (√2 * b)) := by
    rw [refKernel_series hB]
    refine le_trans (le_trans (le_abs_self _) ?_) (mul_le_mul_of_nonneg_left h5 (by norm_num))
    rw [← tsum_mul_left, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (h4.mul_left 4).hasSum fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (weight_pos _ k), mul_comm]
    have := weight_pos (√2 * b) k
    gcongr
    nlinarith [cosB_abs k x, cosB_abs k t, abs_nonneg (cosB k x), abs_nonneg (cosB k t)]
  calc _ ≤ √2 * E * (4 * (3 / (√2 * b))) := h3.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- The kernel of the mean slope. -/
def sineKernel (b x t : ℝ) : ℝ := ∑' k : ℕ, weight b k * sinB k x * sinB k t

theorem sineKernel_abs (hb : 0 < b) (x t : ℝ) : |sineKernel b x t| ≤ refKernel b x t := by
  have e1 (m : ℤ) : x - (t + 2*m) = x - t - 2*m := by ring
  have e2 (m : ℤ) : x - (-t + 2*m) = x + t - 2*m := by ring
  have h1 : sineKernel b x t = ∑' m : ℤ, gaussKernel b (x - t - 2*m) -
      ∑' m : ℤ, gaussKernel b (x + t - 2*m) := by
    rw [images_tsum hb, images_tsum hb, sub_sub_sub_cancel_right,
      ← (cos_summable hb _).tsum_sub (cos_summable hb _)]
    refine tsum_congr fun k => ?_
    rw [show Real.pi * k * (x - t) = Real.pi * k * x - Real.pi * k * t by ring,
      show Real.pi * k * (x + t) = Real.pi * k * x + Real.pi * k * t by ring,
      Real.cos_sub, Real.cos_add, sinB, sinB]
    linear_combination weight b k * Real.sin (Real.pi * k * x) * Real.sin (Real.pi * k * t) *
      Real.mul_self_sqrt (zero_le_two (α := ℝ))
  have h2 (u : ℝ) : 0 ≤ ∑' m : ℤ, gaussKernel b (u - 2*m) :=
    tsum_nonneg fun m => gaussKernel_nonneg hb.le _
  have h3 : refKernel b x t = ∑' m : ℤ, gaussKernel b (x - t - 2*m) +
      ∑' m : ℤ, gaussKernel b (x + t - 2*m) := by
    simp only [refKernel, e1, e2]
    exact (images_summable hb _).tsum_add (images_summable hb _)
  rw [h1, h3, abs_le]
  constructor <;> linarith [h2 (x - t), h2 (x + t)]

/-! ### The maximal function -/

/-- The constant in the maximal bound. -/
def kerC : ℝ≥0∞ := 48 * ∑' m : ℕ, ENNReal.ofReal (((m:ℝ) + 1) * Real.exp (-(m:ℝ) ^ 2 / 4))

theorem kerC_ne_top : kerC ≠ ∞ := by
  refine ENNReal.mul_ne_top (by norm_num) ?_
  have h1 := (Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 1/4) (by norm_num)).add
    (Real.summable_pow_mul_exp_neg_nat_mul 0 (r := 1/4) (by norm_num))
  have h2 : Summable fun m : ℕ => ((m:ℝ) + 1) * Real.exp (-(m:ℝ) ^ 2 / 4) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h1
    rw [pow_one, pow_zero, ← add_mul]
    gcongr
    have : (m:ℝ) ≤ (m:ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
    linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) h2]
  exact ENNReal.ofReal_ne_top

/-- |v| on (0,1], and zero elsewhere. -/
def cut (v : ℝ → ℝ) (t : ℝ) : ℝ := (Ioc (0:ℝ) 1).indicator (fun t => |v t|) t

theorem cut_nonneg (v : ℝ → ℝ) (t : ℝ) : 0 ≤ cut v t := indicator_nonneg (fun _ _ => abs_nonneg _) t

/-- **Smoothing is bounded by the maximal function**, for every b ≤ 1. -/
theorem smooth_le_maxFn (hv : Measurable v) (hb : 0 < b) (hb1 : b ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal |∫ t in (0:ℝ)..1, sineKernel b x t * v t| ≤
      kerC * maxFn (fun t => ENNReal.ofReal (cut v t)) x := by
  set G := fun t => ENNReal.ofReal (cut v t) with hG
  have hGm : Measurable G := (hv.abs.indicator measurableSet_Ioc).ennreal_ofReal
  let w (m : ℕ) : ℝ := Real.exp (-(m:ℝ) ^ 2 / 4)
  let I (m : ℕ) : Set ℝ := Icc (x - (m+1)*b) (x + (m+1)*b)
  have h1 (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : ENNReal.ofReal |sineKernel b x t * v t| ≤
      ENNReal.ofReal (12 / b) * ∑' m : ℕ, (I m).indicator (fun t => ENNReal.ofReal (w m) * G t) t := by
    have h2 := (sineKernel_abs hb x t).trans (refKernel_le hb hb1 hx (Ioc_subset_Icc_self ht))
    set s := |x - t| / b with hs
    have hs0 : 0 ≤ s := by positivity
    have h3 : t ∈ I ⌊s⌋₊ := by
      have h4 := (Nat.lt_floor_add_one s).le
      rw [hs, div_le_iff₀ hb, ← hs] at h4
      obtain ⟨h5, h6⟩ := abs_le.1 h4
      exact ⟨by linarith, by linarith⟩
    have h4 : Real.exp (-(x - t) ^ 2 / (4 * b ^ 2)) ≤ w ⌊s⌋₊ := by
      simp only [w]
      rw [Real.exp_le_exp]
      have h5 := Nat.floor_le hs0
      have h6 : (⌊s⌋₊:ℝ) ^ 2 ≤ s ^ 2 := by gcongr
      have h7 : s ^ 2 = (x - t) ^ 2 / b ^ 2 := by rw [hs, div_pow, sq_abs]
      have h8 : -(x - t) ^ 2 / (4 * b ^ 2) = -((x - t) ^ 2 / b ^ 2) / 4 := by field_simp
      rw [h8, ← h7]; linarith
    have h5 : G t = ENNReal.ofReal |v t| := by simp only [hG, cut, indicator_of_mem ht]
    calc ENNReal.ofReal |sineKernel b x t * v t|
        ≤ ENNReal.ofReal (12 / b * w ⌊s⌋₊ * |v t|) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul]
          gcongr
          exact h2.trans (by gcongr)
      _ = ENNReal.ofReal (12 / b) * (ENNReal.ofReal (w ⌊s⌋₊) * G t) := by
          have : 0 ≤ w ⌊s⌋₊ := (Real.exp_pos _).le
          rw [h5, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ _ := by
          gcongr
          refine le_trans (le_of_eq ?_) (le_tsum _ ⌊s⌋₊)
          rw [indicator_of_mem h3]
  have hm (m : ℕ) : Measurable ((I m).indicator fun t => ENNReal.ofReal (w m) * G t) :=
    (hGm.const_mul _).indicator measurableSet_Icc
  calc ENNReal.ofReal |∫ t in (0:ℝ)..1, sineKernel b x t * v t|
      ≤ ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal |sineKernel b x t * v t| := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        simp only [← Real.eNorm_eq_ofReal_abs]
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (12 / b) *
          ∑' m : ℕ, (I m).indicator (fun t => ENNReal.ofReal (w m) * G t) t :=
        setLIntegral_mono' measurableSet_Ioc h1
    _ ≤ ∫⁻ t, ENNReal.ofReal (12 / b) *
          ∑' m : ℕ, (I m).indicator (fun t => ENNReal.ofReal (w m) * G t) t := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (12 / b) * ∑' m : ℕ, ENNReal.ofReal (w m) * ∫⁻ t in I m, G t := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum fun m => (hm m).aemeasurable]
        congr 1
        refine tsum_congr fun m => ?_
        rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (12 / b) * ∑' m : ℕ, ENNReal.ofReal (w m) *
          (2 * maxFn G x * ENNReal.ofReal (2 * (m+1) * b)) := by
        gcongr with m
        have hr : 0 < ((m:ℝ)+1)*b := by positivity
        refine (mean_le_maxFn (h := G) (x := x) (by linarith) ⟨by linarith, by linarith⟩).trans_eq ?_
        congr 2; ring
    _ = ENNReal.ofReal (12 / b) * ∑' m : ℕ, (ENNReal.ofReal (4 * b) * maxFn G x) *
          ENNReal.ofReal (((m:ℝ) + 1) * w m) := by
        congr 1
        refine tsum_congr fun m => ?_
        have hw : 0 ≤ w m := (Real.exp_pos _).le
        rw [show 2 * ((m:ℝ)+1) * b = 2 * (b * (m+1)) by ring, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul hb.le, ENNReal.ofReal_mul (show (0:ℝ) ≤ 4 by norm_num),
          ENNReal.ofReal_mul (show (0:ℝ) ≤ (m:ℝ)+1 by positivity), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_ofNat]
        ring
    _ = _ := by
        rw [ENNReal.tsum_mul_left, kerC, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), show 12 / b * (4 * b) = 48 by field_simp; norm_num,
          ENNReal.ofReal_ofNat]
        simp only [w]; ring

/-! ### The bias -/

/-- The slope of f minus its sine polynomial of degree M. -/
def highSlope (M : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x - lowSlope M f x

/-- The error of smoothing for the sine polynomial. -/
def lowErr (M : ℕ) (f : ℝ → ℝ) (β : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, 2 * (1 - weight β k) * |Real.pi * k * coef f k|

theorem lowErr_nonneg (M : ℕ) (f : ℝ → ℝ) (β : ℝ) : 0 ≤ lowErr M f β :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by linarith [weight_le_one β k]) (abs_nonneg _)

theorem highSlope_memLp (h : H1Density f) (M : ℕ) : MemLp (highSlope M f) 2 unitVol :=
  (deriv_memLp h).sub (sinePoly_memLp M _)

theorem highSlope_meas (f : ℝ → ℝ) (M : ℕ) : Measurable (highSlope M f) :=
  (measurable_deriv f).sub (sinePoly_cont M _).measurable

theorem unit_int {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) : IntervalIntegrable u volume 0 1 := by
  simpa using mul_int hu (FrequencyRule.cont_memLp (continuous_const (y := (1:ℝ))))

theorem high_coef (h : H1Density f) (M k : ℕ) :
    ∫ t in (0:ℝ)..1, sinB k t * highSlope M f t =
      if k ∈ Finset.Icc 1 M then 0 else -(Real.pi * k * coef f k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sinB_zero]
  have hs := FrequencyRule.cont_memLp (sinB_cont k)
  have h1 : ∫ t in (0:ℝ)..1, sinB k t * highSlope M f t =
      (∫ t in (0:ℝ)..1, deriv f t * sinB k t) - ∫ t in (0:ℝ)..1, lowSlope M f t * sinB k t := by
    rw [← intervalIntegral.integral_sub (mul_int (deriv_memLp h) hs)
      (mul_int (u := lowSlope M f) (sinePoly_memLp M _) hs)]
    exact intervalIntegral.integral_congr fun t _ => by simp only [highSlope]; ring
  have h2 : ∫ t in (0:ℝ)..1, lowSlope M f t * sinB k t =
      if k ∈ Finset.Icc 1 M then -(Real.pi * k * coef f k) else 0 := by
    simp only [lowSlope, sinePoly, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (by fun_prop : Continuous fun t => -(Real.pi * j) * coef f j * sinB j t * sinB k t).intervalIntegrable _ _]
    have e (j : ℕ) (hj : j ∈ Finset.Icc 1 M) :
        ∫ t in (0:ℝ)..1, -(Real.pi * j) * coef f j * sinB j t * sinB k t =
          if j = k then -(Real.pi * k * coef f k) else 0 := by
      simp only [mul_assoc (-(Real.pi * (j:ℝ)) * coef f j)]
      rw [intervalIntegral.integral_const_mul, sinB_ortho (Finset.mem_Icc.1 hj).1 hk]
      split_ifs with hjk
      · subst hjk; ring
      · ring
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  rw [h1, h2, SlopeRule.slope_coef h hk]
  split_ifs <;> ring

/-- The bias, split into frequencies up to M and the rest. -/
theorem bias_split (h : H1Density f) (hb : 0 < b) (M : ℕ) (x : ℝ) :
    slopeSum (meanCoef f b) x - deriv f x =
      (∫ t in (0:ℝ)..1, sineKernel b x t * highSlope M f t) +
        ∑ k ∈ Finset.Icc 1 M, (1 - weight b k) * (Real.pi * k * coef f k) * sinB k x -
        highSlope M f x := by
  have hc : Fast fun k => weight b k * sinB k x := fast_weight hb fun k => sinB_abs k x
  have h1 := hc.pairing sinB_abs sinB_cont (unit_int (highSlope_memLp h M))
  simp only [high_coef h] at h1
  have h2 : HasSum (fun k => if k ∈ Finset.Icc 1 M then
      -(weight b k * (Real.pi * k * coef f k) * sinB k x) else 0)
      (∑ k ∈ Finset.Icc 1 M, -(weight b k * (Real.pi * k * coef f k) * sinB k x)) := by
    have h0 : HasSum (fun k => if k ∈ Finset.Icc 1 M then
        -(weight b k * (Real.pi * k * coef f k) * sinB k x) else 0)
        (∑ k ∈ Finset.Icc 1 M, if k ∈ Finset.Icc 1 M then
          -(weight b k * (Real.pi * k * coef f k) * sinB k x) else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
    rwa [Finset.sum_congr rfl fun k hk => ite_eq_left hk] at h0
  have h3 : slopeSum (meanCoef f b) x = (∫ t in (0:ℝ)..1, sineKernel b x t * highSlope M f t) +
      ∑ k ∈ Finset.Icc 1 M, -(weight b k * (Real.pi * k * coef f k) * sinB k x) := by
    refine Eq.trans (tsum_congr fun k => ?_) (h1.add h2).tsum_eq
    rw [meanCoef]
    split_ifs <;> ring
  have h4 : deriv f x = highSlope M f x + ∑ k ∈ Finset.Icc 1 M, -(Real.pi * k * coef f k) * sinB k x := by
    rw [highSlope, lowSlope, sinePoly, sub_add]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k _ => by ring, sub_zero]
  rw [h3]
  conv_lhs => rw [h4]
  rw [add_sub_assoc, sub_add_eq_sub_sub_swap, ← Finset.sum_sub_distrib, add_sub_assoc]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The bound for the bias of all bandwidths up to β. -/
def biasBound (f : ℝ → ℝ) (M : ℕ) (β x : ℝ) : ℝ :=
  (kerC * maxFn (fun t => ENNReal.ofReal (cut (highSlope M f) t)) x).toReal +
    |highSlope M f x| + lowErr M f β

theorem biasBound_nonneg (f : ℝ → ℝ) (M : ℕ) (β x : ℝ) : 0 ≤ biasBound f M β x :=
  add_nonneg (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (lowErr_nonneg M f β)

/-- The L² norm of the maximal function. -/
theorem max_sq (h : H1Density f) (M : ℕ) :
    ∫⁻ x, (kerC * maxFn (fun t => ENNReal.ofReal (cut (highSlope M f) t)) x) ^ 2 ≤
      kerC ^ 2 * 32 * ENNReal.ofReal (sqDist (lowSlope M f) (deriv f)) := by
  have hm := highSlope_meas f M
  have hcm : Measurable (cut (highSlope M f)) := hm.abs.indicator measurableSet_Ioc
  have hi : Integrable (cut (highSlope M f)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (unit_int (highSlope_memLp h M)).abs).integrable_indicator measurableSet_Ioc
  have h1 : ∫⁻ x, ENNReal.ofReal (cut (highSlope M f) x) ^ 2 =
      ENNReal.ofReal (sqDist (lowSlope M f) (deriv f)) := by
    rw [sqDist_eq, ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => sq_nonneg _), unitVol,
      ← lintegral_indicator measurableSet_Ioc]
    · refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Ioc (0:ℝ) 1
      · rw [indicator_of_mem hx, cut, indicator_of_mem hx, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
          highSlope]
        congr 1; ring
      · rw [indicator_of_notMem hx, cut, indicator_of_notMem hx]; simp
    · refine (highSlope_memLp h M).integrable_sq.congr (ae_of_all _ fun x => ?_)
      simp only [highSlope]; ring
  simp only [mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top kerC_ne_top), mul_assoc, ← h1]
  gcongr
  exact maxFn_sq hcm (cut_nonneg _) hi

theorem max_finite (h : H1Density f) (M : ℕ) :
    ∀ᵐ x, kerC * maxFn (fun t => ENNReal.ofReal (cut (highSlope M f) t)) x < ∞ := by
  have hm : Measurable fun x => (kerC * maxFn (fun t => ENNReal.ofReal (cut (highSlope M f) t)) x) ^ 2 :=
    ((maxFn_measurable _).const_mul _).pow_const 2
  have h1 := ae_lt_top hm (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top kerC_ne_top) (by norm_num)) ENNReal.ofReal_ne_top) (max_sq h M))
  exact h1.mono fun x hx => lt_top_iff_ne_top.2 fun hx' => by simp [hx'] at hx

/-- **The bias at almost every x, for all bandwidths up to β at once.** -/
theorem bias_le (h : H1Density f) (M : ℕ) (hβ : β ≤ 1) :
    ∀ᵐ x ∂unitVol, ∀ b, 0 < b → b ≤ β →
      |slopeSum (meanCoef f b) x - deriv f x| ≤ biasBound f M β x := by
  filter_upwards [ae_restrict_of_ae (max_finite h M), ae_restrict_mem measurableSet_Ioc]
    with x hx hx1 b hb hbβ
  have h1 := smooth_le_maxFn (highSlope_meas f M) hb (hbβ.trans hβ) (Ioc_subset_Icc_self hx1)
  rw [ENNReal.ofReal_le_iff_le_toReal hx.ne] at h1
  have h2 : |∑ k ∈ Finset.Icc 1 M, (1 - weight b k) * (Real.pi * k * coef f k) * sinB k x| ≤
      lowErr M f β := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have h3 := weight_le_one b k
    have h4 := weight_anti hb.le hbβ k
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - weight b k)]
    calc _ ≤ (1 - weight β k) * |Real.pi * k * coef f k| * 2 := by
          have := sinB_abs k x
          have : 0 ≤ 1 - weight β k := by linarith
          gcongr
      _ = _ := by ring
  rw [bias_split h hb M x, biasBound]
  refine (abs_sub _ _).trans ?_
  linarith [abs_add_le (∫ t in (0:ℝ)..1, sineKernel b x t * highSlope M f t)
    (∑ k ∈ Finset.Icc 1 M, (1 - weight b k) * (Real.pi * k * coef f k) * sinB k x)]

/-- The size of the bound. -/
def biasSize (f : ℝ → ℝ) (M : ℕ) (β : ℝ) : ℝ :=
  3 * ((kerC ^ 2 * 32).toReal + 1) * sqDist (lowSlope M f) (deriv f) + 3 * lowErr M f β ^ 2

theorem biasBound_sq (h : H1Density f) (M : ℕ) (β : ℝ) :
    MemLp (biasBound f M β) 2 unitVol ∧ ∫ x in (0:ℝ)..1, biasBound f M β x ^ 2 ≤ biasSize f M β := by
  have := unitVol_isProb
  set F := fun x => kerC * maxFn (fun t => ENNReal.ofReal (cut (highSlope M f) t)) x with hF
  have hFm : Measurable F := (maxFn_measurable _).const_mul _
  have hK : kerC ^ 2 * 32 ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top kerC_ne_top) (by norm_num)
  set S := sqDist (lowSlope M f) (deriv f) with hS
  have hS0 : 0 ≤ S := sqDist_nonneg _ _
  have h1 : ∫⁻ x, ENNReal.ofReal ((F x).toReal ^ 2) ∂unitVol ≤
      ENNReal.ofReal ((kerC ^ 2 * 32).toReal * S) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
    refine le_trans ?_ (max_sq h M)
    refine (lintegral_mono fun x => ?_).trans (setLIntegral_le_lintegral _ _)
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    gcongr
    exact ENNReal.ofReal_toReal_le
  have h2 : Integrable (fun x => (F x).toReal ^ 2) unitVol := by
    refine ⟨(hFm.ennreal_toReal.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have h3 : ∫ x, (F x).toReal ^ 2 ∂unitVol ≤ (kerC ^ 2 * 32).toReal * S := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) h2.1]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have h4 : MemLp (fun x => (F x).toReal) 2 unitVol :=
    (memLp_two_iff_integrable_sq hFm.ennreal_toReal.aestronglyMeasurable).2 h2
  have h5 := highSlope_memLp h M
  have hm : MemLp (biasBound f M β) 2 unitVol := (h4.add h5.abs).add (memLp_const _)
  refine ⟨hm, ?_⟩
  have h6 : ∫ x, highSlope M f x ^ 2 ∂unitVol = S := by
    rw [hS, sqDist_eq]; exact integral_congr_ae (ae_of_all _ fun x => by simp only [highSlope]; ring)
  have i1 := h2.const_mul 3
  have i2 := h5.integrable_sq.const_mul 3
  have i3 : Integrable (fun _ : ℝ => 3 * lowErr M f β ^ 2) unitVol := integrable_const _
  rw [intervalIntegral.integral_of_le zero_le_one]
  change ∫ x, biasBound f M β x ^ 2 ∂unitVol ≤ _
  calc ∫ x, biasBound f M β x ^ 2 ∂unitVol
      ≤ ∫ x, (3 * (F x).toReal ^ 2 + 3 * highSlope M f x ^ 2 + 3 * lowErr M f β ^ 2) ∂unitVol := by
        refine integral_mono hm.integrable_sq ((i1.add i2).add i3) fun x => ?_
        simp only [biasBound]
        rw [← sq_abs (highSlope M f x)]
        nlinarith [sq_nonneg ((F x).toReal - |highSlope M f x|),
          sq_nonneg ((F x).toReal - lowErr M f β), sq_nonneg (|highSlope M f x| - lowErr M f β)]
    _ = 3 * ∫ x, (F x).toReal ^ 2 ∂unitVol + 3 * S + 3 * lowErr M f β ^ 2 := by
        have a1 := integral_add (i1.add i2) i3
        have a2 := integral_add i1 i2
        simp only [Pi.add_apply] at a1 a2
        rw [a1, a2, integral_const_mul, integral_const_mul, h6, integral_const, probReal_univ,
          one_smul]
    _ ≤ _ := by rw [biasSize]; linarith

theorem lowErr_tendsto (f : ℝ → ℝ) (M : ℕ) : Tendsto (lowErr M f) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (lowErr M f) := by unfold lowErr weight; fun_prop
  have := hc.tendsto 0
  simpa [lowErr, weight] using this

/-- **The bias is small in L², uniformly in the bandwidth.** If β_n → 0 there are r_n with
∫₀¹ r_n² → 0 such that |E g_b' - f'| ≤ r_n almost everywhere on [0,1] for all b ≤ β_n at once. -/
theorem bias_sup (h : H1Density f) {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ → ℝ, (∀ n x, 0 ≤ r n x) ∧ (∀ n, MemLp (r n) 2 unitVol) ∧
      Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x ^ 2) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ x ∂unitVol, ∀ b, 0 < b → b ≤ β n →
        |slopeSum (meanCoef f b) x - deriv f x| ≤ r n x := by
  have h0 (M n : ℕ) : 0 ≤ biasSize f M (β n) := by
    have := sqDist_nonneg (lowSlope M f) (deriv f)
    have h2 : 0 ≤ (kerC ^ 2 * 32).toReal := ENNReal.toReal_nonneg
    unfold biasSize; positivity
  have hbd (n : ℕ) : BddBelow (range fun M => biasSize f M (β n)) :=
    ⟨0, by rintro _ ⟨M, rfl⟩; exact h0 M n⟩
  have hM (n : ℕ) : ∃ M, biasSize f M (β n) < (⨅ M, biasSize f M (β n)) + 1/((n:ℝ)+1) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose M hM using hM
  refine ⟨fun n => biasBound f (M n) (β n), fun n => biasBound_nonneg f _ _,
    fun n => (biasBound_sq h _ _).1, ?_,
    (hβ.eventually_le_const zero_lt_one).mono fun n hn => bias_le h (M n) hn⟩
  have h1 : Tendsto (fun n => biasSize f (M n) (β n)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (h0 _ n), fun ε hε => ?_⟩
    have h2 := (lowSlope_tendsto h).const_mul (3 * ((kerC ^ 2 * 32).toReal + 1))
    rw [mul_zero] at h2
    obtain ⟨m, hm⟩ := (h2.eventually_lt_const (show 0 < ε/3 by positivity)).exists
    have h3 : Tendsto (fun n => 3 * lowErr m f (β n) ^ 2) atTop (𝓝 0) := by
      simpa using (((lowErr_tendsto f m).comp hβ).pow 2).const_mul 3
    filter_upwards [h3.eventually_lt_const (show 0 < ε/3 by positivity),
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
        (show 0 < ε/3 by positivity)] with n h4 h5
    have h6 := ciInf_le (hbd n) m
    have h7 := hM n
    have h8 : biasSize f m (β n) < ε/3 + ε/3 := by unfold biasSize; linarith
    linarith
  exact squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
    (fun n => (biasBound_sq h _ _).2) h1

end OracleCount.KernelSlope
