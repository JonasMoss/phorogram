module

public import KernelPilot.Kernel
public import FrequencyRule.Cosine
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The Gaussian kernel reflected at 0 and 1

The kernel `refKernel` puts a normal density at every image of the observation t under reflection at
0 and 1, these are t + 2m and -t + 2m for m in ℤ. By Poisson summation it is the cosine series
with weights e^{-(πkb)²/2} (`refKernel_series`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open FrequencyRule
variable {b u x t : ℝ} {k : ℕ}

/-- The Gaussian kernel with bandwidth b, reflected at 0 and 1. The sum is over all images of t. -/
def refKernel (b x t : ℝ) : ℝ :=
  ∑' m : ℤ, (gaussKernel b (x - (t + 2*m)) + gaussKernel b (x - (-t + 2*m)))

/-- What the smoothing does to frequency k. -/
def weight (b : ℝ) (k : ℕ) : ℝ := Real.exp (-(Real.pi * k * b) ^ 2 / 2)

theorem weight_pos (b : ℝ) (k : ℕ) : 0 < weight b k := Real.exp_pos _

theorem weight_le_one (b : ℝ) (k : ℕ) : weight b k ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.pi * k * b)])

@[simp] theorem weight_zero (b : ℝ) : weight b 0 = 1 := by simp [weight]

theorem weight_anti (hb : 0 ≤ b) {y : ℝ} (hy : b ≤ y) (k : ℕ) : weight y k ≤ weight b k := by
  unfold weight; gcongr

/-! ### Sums of the weights -/

/-- The constants in `weight_power`. -/
def powC (p : ℕ) : ℝ := 2 ^ p * p.factorial

theorem powC_pos (p : ℕ) : 0 < powC p := by unfold powC; positivity

theorem pow_exp_le (p : ℕ) (y : ℝ) :
    (y ^ 2) ^ p * Real.exp (-y ^ 2) ≤ 2 * powC p * Real.exp (-y) := by
  have h1 := Real.pow_div_factorial_le_exp (x := y ^ 2 / 2) (by positivity) p
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
  have h2 : Real.exp (y - y ^ 2 / 2) ≤ 2 := by
    refine (Real.exp_le_exp.2 (show y - y ^ 2 / 2 ≤ 1 / 2 by nlinarith [sq_nonneg (y - 1)])).trans ?_
    have h3 : Real.exp (1/2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1/2)]
  have e1 : Real.exp (-y ^ 2) = Real.exp (y - y ^ 2 / 2) * Real.exp (-(y ^ 2 / 2)) * Real.exp (-y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (y ^ 2 / 2) * Real.exp (-(y ^ 2 / 2)) = 1 := by rw [← Real.exp_add]; simp
  calc (y ^ 2) ^ p * Real.exp (-y ^ 2)
      ≤ (Real.exp (y ^ 2 / 2) * p.factorial * 2 ^ p) *
          (2 * Real.exp (-(y ^ 2 / 2)) * Real.exp (-y)) := by rw [e1]; gcongr
    _ = 2 * powC p * Real.exp (-y) * (Real.exp (y ^ 2 / 2) * Real.exp (-(y ^ 2 / 2))) := by
        unfold powC; ring
    _ = _ := by rw [e2, mul_one]

theorem weight_sq (b : ℝ) (k : ℕ) : weight b k ^ 2 = Real.exp (-(Real.pi * k * b) ^ 2) := by
  rw [weight, sq, ← Real.exp_add]; congr 1; ring

/-- The geometric series behind the bounds, without its first term. -/
theorem geo_sum (hb : 0 < b) : Summable (fun k : ℕ => Real.exp (-(Real.pi * k * b))) ∧
    ∑' k : ℕ, Real.exp (-(Real.pi * (k+1 : ℕ) * b)) ≤ 1 / (Real.pi * b) := by
  have hy : 0 < Real.pi * b := by positivity
  have h1 : Real.exp (-(Real.pi * b)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have e (k : ℕ) : Real.exp (-(Real.pi * k * b)) = Real.exp (-(Real.pi * b)) ^ k := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hs := summable_geometric_of_lt_one (Real.exp_pos _).le h1
  refine ⟨by simpa only [e] using hs, ?_⟩
  simp only [e, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (Real.exp_pos _).le h1, ← div_eq_inv_mul,
    div_le_div_iff₀ (by linarith) hy]
  have h2 := Real.add_one_le_exp (Real.pi * b)
  have h3 : Real.exp (Real.pi * b) * Real.exp (-(Real.pi * b)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-(Real.pi * b))]

/-- The weighted moments of the squared weights. -/
theorem weight_power (hb : 0 < b) (p : ℕ) :
    Summable (fun k : ℕ => ((Real.pi * k) ^ 2) ^ (p+1) * weight b k ^ 2) ∧
    ∑' k : ℕ, ((Real.pi * k) ^ 2) ^ (p+1) * weight b k ^ 2 ≤ powC (p+1) / b ^ (2*p+3) := by
  obtain ⟨h1, h2⟩ := geo_sum hb
  have hp (k : ℕ) : ((Real.pi * k) ^ 2) ^ (p+1) * weight b k ^ 2 ≤
      2 * powC (p+1) / (b ^ 2) ^ (p+1) * Real.exp (-(Real.pi * k * b)) := by
    have := pow_exp_le (p+1) (Real.pi * k * b)
    rw [mul_pow (Real.pi * k) b, mul_pow] at this
    rw [weight_sq, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_pow (Real.pi * k) b]
    linarith
  have hs : Summable (fun k : ℕ => ((Real.pi * k) ^ 2) ^ (p+1) * weight b k ^ 2) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hp (h1.mul_left _)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_mul, zero_add]
  have h3 := (summable_nat_add_iff 1).2 h1
  have hC := powC_pos (p+1)
  calc _ ≤ ∑' k : ℕ, 2 * powC (p+1) / (b ^ 2) ^ (p+1) * Real.exp (-(Real.pi * (k+1 : ℕ) * b)) :=
        ((summable_nat_add_iff 1).2 hs).tsum_le_tsum (fun k => hp (k+1)) (h3.mul_left _)
    _ ≤ 2 * powC (p+1) / (b ^ 2) ^ (p+1) * (1 / (Real.pi * b)) := by rw [tsum_mul_left]; gcongr
    _ = 2 / Real.pi * (powC (p+1) / b ^ (2*p+3)) := by
        rw [← pow_mul, show 2*p+3 = 2*(p+1) + 1 by ring, pow_succ b]; field_simp
    _ ≤ 1 * (powC (p+1) / b ^ (2*p+3)) := by
        gcongr; rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    _ = _ := one_mul _

/-- The weights beat every power. -/
theorem weight_summable (hb : 0 < b) (p : ℕ) : Summable fun k : ℕ => (Real.pi * k) ^ p * weight b k := by
  have hr : 0 < (Real.pi * b) ^ 2 / 2 := by positivity
  have h := (Real.summable_pow_mul_exp_neg_nat_mul p hr).mul_left (Real.pi ^ p)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (weight_pos b k).le)
    (fun k => ?_) h
  rw [mul_pow, mul_assoc]
  gcongr
  rw [weight, Real.exp_le_exp]
  have h1 : (k:ℝ) ≤ (k:ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
  nlinarith

/-! ### Poisson summation -/

theorem quad_summable {α : ℝ} (hα : 0 < α) (β : ℂ) :
    Summable fun n : ℤ => Complex.exp (-α * n ^ 2 + β * n) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := (summable_jacobiTheta₂_term_iff (β / (2 * Real.pi * Complex.I))
    (((α / Real.pi : ℝ) : ℂ) * Complex.I)).2 (by
      rw [Complex.mul_I_im]
      simpa using div_pos hα Real.pi_pos)
  refine h.congr fun n => ?_
  rw [jacobiTheta₂_term]
  congr 1
  push_cast
  have hI := Complex.I_ne_zero
  field_simp
  linear_combination (α:ℂ) * n ^ 2 * Complex.I_sq

theorem image_eq (hb : 0 < b) (u : ℝ) (m : ℤ) :
    Complex.exp (-Real.pi / ((Real.pi * b ^ 2 / 2 : ℝ) : ℂ) * (m + Complex.I * (Complex.I * u / 2)) ^ 2) =
      ((b * √(2 * Real.pi) * gaussKernel b (u - 2*m) : ℝ) : ℂ) := by
  have h2 : b * √(2 * Real.pi) ≠ 0 := by positivity
  rw [gaussKernel, mul_div_cancel₀ _ h2, Complex.ofReal_exp]
  congr 1
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show (m:ℂ) + Complex.I * (Complex.I * u / 2) = m - u / 2 by
    linear_combination (u / 2 : ℂ) * Complex.I_sq]
  push_cast
  field_simp
  ring

theorem images_summable (hb : 0 < b) (u : ℝ) :
    Summable fun m : ℤ => gaussKernel b (u - 2*m) := by
  have h2 : b * √(2 * Real.pi) ≠ 0 := by positivity
  have h := (quad_summable (α := 2 / b ^ 2) (by positivity) ((2 * u / b ^ 2 : ℝ) : ℂ)).mul_left
    (Complex.exp ((-(u ^ 2 / (2 * b ^ 2)) : ℝ) : ℂ))
  have h3 : Summable fun m : ℤ => ((b * √(2 * Real.pi) * gaussKernel b (u - 2*m) : ℝ) : ℂ) := by
    refine h.congr fun m => ?_
    rw [← image_eq hb, ← Complex.exp_add]
    congr 1
    have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show (m:ℂ) + Complex.I * (Complex.I * u / 2) = m - u / 2 by
      linear_combination (u / 2 : ℂ) * Complex.I_sq]
    push_cast
    field_simp
    ring
  exact (summable_mul_left_iff h2).1 (Complex.summable_ofReal.1 h3)

theorem cos_summable (hb : 0 < b) (u : ℝ) :
    Summable fun k : ℕ => weight b k * Real.cos (Real.pi * k * u) := by
  have h := weight_summable hb 0
  simp only [pow_zero, one_mul] at h
  refine h.of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos b k)]
  exact mul_le_of_le_one_right (weight_pos b k).le (Real.abs_cos_le_one _)

/-- **Poisson summation.** The normal densities at the points of u + 2ℤ sum to a cosine series. -/
theorem images_tsum (hb : 0 < b) (u : ℝ) :
    ∑' m : ℤ, gaussKernel b (u - 2*m) =
      ∑' k : ℕ, weight b k * Real.cos (Real.pi * k * u) - 1/2 := by
  have ha : 0 < Real.pi * b ^ 2 / 2 := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ((Real.pi * b ^ 2 / 2 : ℝ) : ℂ))
    (by simpa only [Complex.ofReal_re] using ha) (Complex.I * u / 2)
  simp only [image_eq hb] at h
  rw [← Complex.ofReal_tsum, tsum_mul_left] at h
  have hr : (1:ℂ) / ((Real.pi * b ^ 2 / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((1 / √(Real.pi * b ^ 2 / 2) : ℝ) : ℂ) := by
    have e := Complex.ofReal_cpow ha.le (1/2)
    rw [Complex.ofReal_div 1 2, Complex.ofReal_one, Complex.ofReal_ofNat] at e
    rw [Real.sqrt_eq_rpow, ← e]
    generalize (Real.pi * b ^ 2 / 2) ^ (1/2 : ℝ) = q
    push_cast; rfl
  rw [hr, ← Complex.ofReal_mul] at h
  have h2 : 1 / √(Real.pi * b ^ 2 / 2) * (b * √(2 * Real.pi)) = 2 := by
    have e : √(2 * Real.pi) * b = 2 * √(Real.pi * b ^ 2 / 2) := by
      rw [← Real.sqrt_sq hb.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hb.le,
        ← Real.sqrt_sq (zero_le_two (α := ℝ)), ← Real.sqrt_mul (by positivity),
        Real.sqrt_sq (zero_le_two (α := ℝ))]
      congr 1; ring
    have h0 : √(Real.pi * b ^ 2 / 2) ≠ 0 := (Real.sqrt_pos.2 ha).ne'
    rw [mul_comm b, e]; field_simp
  rw [← mul_assoc, h2] at h
  set c : ℤ → ℂ := fun n => Complex.exp (-Real.pi * ((Real.pi * b ^ 2 / 2 : ℝ) : ℂ) * n ^ 2 +
    2 * Real.pi * (Complex.I * u / 2) * n) with hc
  have hs : Summable c := by
    refine (quad_summable (α := Real.pi * (Real.pi * b ^ 2 / 2)) (by positivity)
      (2 * Real.pi * (Complex.I * u / 2))).congr fun n => ?_
    simp only [hc]; congr 1; push_cast; ring
  have h3 := hs.hasSum.nat_add_neg
  have h4 (k : ℕ) : c k + c (-(k:ℤ)) = ((2 * (weight b k * Real.cos (Real.pi * k * u)) : ℝ) : ℂ) := by
    have e1 : c k = Complex.exp ((-(Real.pi * k * b) ^ 2 / 2 : ℝ) : ℂ) *
        Complex.exp (((Real.pi * k * u : ℝ) : ℂ) * Complex.I) := by
      simp only [hc]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : c (-(k:ℤ)) = Complex.exp ((-(Real.pi * k * b) ^ 2 / 2 : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * k * u : ℝ) : ℂ) * Complex.I) := by
      simp only [hc]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2, ← mul_add, ← Complex.two_cos, weight]
    push_cast; ring
  simp only [h4] at h3
  have h5 : c 0 = 1 := by simp [hc]
  have h6 := h3.tsum_eq
  rw [← Complex.ofReal_tsum, tsum_mul_left, h5, h] at h6
  have h7 : 2 * ∑' k : ℕ, weight b k * Real.cos (Real.pi * k * u) =
      2 * ∑' m : ℤ, gaussKernel b (u - 2*m) + 1 := by exact_mod_cast h6
  linarith

theorem cosB_mul (k : ℕ) (x t : ℝ) : Real.cos (Real.pi * k * (x - t)) +
    Real.cos (Real.pi * k * (x + t)) = cosB k x * cosB k t + if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; norm_num [cosB]
  · simp only [cosB, hk, ite_false, add_zero]
    rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
    linear_combination (-(Real.cos (Real.pi * k * x) * Real.cos (Real.pi * k * t))) *
      Real.mul_self_sqrt (zero_le_two (α := ℝ))

/-- **The reflected kernel is a smoothed cosine series.** -/
theorem refKernel_series (hb : 0 < b) (x t : ℝ) :
    refKernel b x t = ∑' k : ℕ, weight b k * (cosB k x * cosB k t) := by
  have e1 (m : ℤ) : x - (t + 2*m) = (x - t) - 2*m := by ring
  have e2 (m : ℤ) : x - (-t + 2*m) = (x + t) - 2*m := by ring
  simp only [refKernel, e1, e2]
  rw [(images_summable hb _).tsum_add (images_summable hb _), images_tsum hb, images_tsum hb,
    sub_add_sub_comm, ← (cos_summable hb _).tsum_add (cos_summable hb _)]
  have h (k : ℕ) : weight b k * (cosB k x * cosB k t) =
      weight b k * Real.cos (Real.pi * k * (x - t)) + weight b k * Real.cos (Real.pi * k * (x + t)) -
        if k = 0 then 1 else 0 := by
    rw [← mul_add, cosB_mul]
    split_ifs with h0
    · subst h0; simp
    · ring
  simp only [h]
  rw [((cos_summable hb _).add (cos_summable hb _)).tsum_sub (hasSum_ite_eq 0 (1:ℝ)).summable,
    tsum_ite_eq]
  norm_num

end OracleCount.KernelSlope
