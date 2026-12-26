module

public import KernelSlope.Kernel
public import SlopeRule.Level
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Cosine series with fast coefficients

`cosSum c` is Σ_k c_k cosB_k and `slopeSum c` its derivative. Both may be differentiated term by term if
the coefficients decay faster than every power (`Fast`). The squared norms are sums over the
frequencies (`slope_parseval`, `slope_energy`, `bend_energy`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule
variable {b A x : ℝ} {k : ℕ} {a c d : ℕ → ℝ} {v : ℝ → ℝ}

/-- The coefficients decay faster than every power of the frequency. -/
def Fast (c : ℕ → ℝ) : Prop := ∀ p : ℕ, Summable fun k : ℕ => (Real.pi * k) ^ p * |c k|

/-- Σ_k c_k cosB_k. -/
def cosSum (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k : ℕ, c k * cosB k x

/-- The derivative of `cosSum c`. -/
def slopeSum (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k : ℕ, -(Real.pi * k * c k) * sinB k x

theorem sinB_zero (x : ℝ) : sinB 0 x = 0 := by simp [sinB]

theorem sinB_abs (k : ℕ) (x : ℝ) : |sinB k x| ≤ 2 := by
  have h2 := Real.mul_self_sqrt (zero_le_two (α := ℝ))
  have h3 := Real.abs_sin_le_one (Real.pi * k * x)
  rw [sinB, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have h4 : √2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  nlinarith [Real.sqrt_nonneg 2, abs_nonneg (Real.sin (Real.pi * k * x))]

theorem cosB_hasDeriv (k : ℕ) (x : ℝ) : HasDerivAt (cosB k) (-(Real.pi * k) * sinB k x) x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show cosB 0 = fun _ => 1 from funext cosB_zero, sinB_zero, mul_zero]
    exact hasDerivAt_const x (1:ℝ)
  · exact cosB_deriv hk x

theorem sinB_hasDeriv (k : ℕ) (x : ℝ) : HasDerivAt (sinB k) (Real.pi * k * cosB k x) x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show sinB 0 = fun _ => 0 from funext sinB_zero, Nat.cast_zero, mul_zero, zero_mul]
    exact hasDerivAt_const x (0:ℝ)
  · exact sinB_deriv hk x

theorem fast_weight (hb : 0 < b) (ha : ∀ k, |a k| ≤ A) : Fast fun k => weight b k * a k := by
  intro p
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((weight_summable hb p).mul_right A)
  rw [abs_mul, abs_of_pos (weight_pos b k), mul_assoc]
  have := weight_pos b k
  gcongr
  exact ha k

namespace Fast

theorem sub (hc : Fast c) (hd : Fast d) : Fast fun k => c k - d k := fun p =>
  Summable.of_nonneg_of_le (fun k => by positivity) (fun k => by
    rw [← mul_add]
    have : 0 ≤ (Real.pi * k) ^ p := by positivity
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) this) ((hc p).add (hd p))

theorem sum_abs (hc : Fast c) : Summable fun k => |c k| := by simpa using hc 0

theorem shift (hc : Fast c) (q : ℕ) : Fast fun k => -((Real.pi * k) ^ q * c k) := fun p =>
  (hc (p+q)).congr fun k => by
    have : 0 ≤ (Real.pi * k) ^ q := by positivity
    rw [abs_neg, abs_mul, abs_of_nonneg this, pow_add, mul_assoc]

/-- A bounded system summed with fast coefficients. -/
theorem summable_term (hc : Fast c) {e : ℕ → ℝ → ℝ} (he : ∀ k x, |e k x| ≤ 2) (x : ℝ) :
    Summable fun k => c k * e k x :=
  (hc.sum_abs.mul_right 2).of_norm_bounded fun k => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (he k x) (abs_nonneg _)

theorem cont_sum (hc : Fast c) {e : ℕ → ℝ → ℝ} (he : ∀ k x, |e k x| ≤ 2)
    (hm : ∀ k, Continuous (e k)) : Continuous fun x => ∑' k, c k * e k x :=
  continuous_tsum (fun k => (hm k).const_mul _) (hc.sum_abs.mul_right 2) fun k x => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (he k x) (abs_nonneg _)

/-- Integrals against an integrable function, term by term. -/
theorem pairing (hc : Fast c) {e : ℕ → ℝ → ℝ} (he : ∀ k x, |e k x| ≤ 2)
    (hm : ∀ k, Continuous (e k)) (hv : IntervalIntegrable v volume 0 1) :
    HasSum (fun k => c k * ∫ x in (0:ℝ)..1, e k x * v x)
      (∫ x in (0:ℝ)..1, (∑' k, c k * e k x) * v x) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (a := (0:ℝ)) (b := 1)
    (μ := volume) (F := fun k x => c k * e k x * v x) (f := fun x => (∑' k, c k * e k x) * v x)
    (fun k x => |c k| * 2 * |v x|) (fun k => ((hm k).const_mul _).aestronglyMeasurable.mul hv.def'.aestronglyMeasurable)
    (fun k => ae_of_all _ fun x _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      gcongr; exact he k x)
    (ae_of_all _ fun x _ => (hc.sum_abs.mul_right 2).mul_right _)
    (by simp only [tsum_mul_right]; exact hv.abs.const_mul _)
    (ae_of_all _ fun x _ => (hc.summable_term he x).hasSum.mul_right _)
  simpa only [mul_assoc, intervalIntegral.integral_const_mul] using h

theorem deriv_cos (hc : Fast c) (x : ℝ) : HasDerivAt (cosSum c) (slopeSum c x) x := by
  refine hasDerivAt_tsum (g := fun k x => c k * cosB k x)
    (g' := fun k x => -(Real.pi * k * c k) * sinB k x) (u := fun k => (Real.pi * k) ^ 1 * |c k| * 2) ((hc 1).mul_right 2)
    (fun k y => ((cosB_hasDeriv k y).const_mul (c k)).congr_deriv (by ring))
    (fun k y => ?_) (y₀ := 0) (hc.summable_term cosB_abs 0) x
  have : 0 ≤ Real.pi * k := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg this, pow_one]
  gcongr
  exact sinB_abs k y

theorem deriv_eq (hc : Fast c) : deriv (cosSum c) = slopeSum c :=
  funext fun x => (hc.deriv_cos x).deriv

theorem slope_cont (hc : Fast c) : Continuous (slopeSum c) := by
  have := (hc.shift 1).cont_sum sinB_abs sinB_cont
  simp only [pow_one] at this
  exact this

theorem deriv_slope (hc : Fast c) (x : ℝ) :
    HasDerivAt (slopeSum c) (cosSum (fun k => -((Real.pi * k) ^ 2 * c k)) x) x := by
  refine hasDerivAt_tsum (g := fun k x => -(Real.pi * k * c k) * sinB k x)
    (g' := fun k x => -((Real.pi * k) ^ 2 * c k) * cosB k x) (u := fun k => (Real.pi * k) ^ 2 * |c k| * 2) ((hc 2).mul_right 2)
    (fun k y => ((sinB_hasDeriv k y).const_mul (-(Real.pi * k * c k))).congr_deriv (by ring))
    (fun k y => ?_) (y₀ := 0) (by
      have := (hc.shift 1).summable_term sinB_abs 0
      simpa only [pow_one] using this) x
  have : 0 ≤ (Real.pi * k) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg this]
  gcongr
  exact cosB_abs k y

theorem cos_cont (hc : Fast c) : Continuous (cosSum c) := hc.cont_sum cosB_abs cosB_cont

theorem slope_coef (hc : Fast c) {j : ℕ} (hj : 0 < j) :
    ∫ x in (0:ℝ)..1, slopeSum c x * sinB j x = -(Real.pi * j * c j) := by
  have hs := (hc.shift 1)
  simp only [pow_one] at hs
  rw [show (∫ x in (0:ℝ)..1, slopeSum c x * sinB j x) = _ from
    (hs.pairing sinB_abs sinB_cont ((sinB_cont j).intervalIntegrable _ _)).tsum_eq.symm, tsum_eq_single j]
  · rw [sinB_ortho hj hj, ite_eq_left rfl, mul_one]
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [sinB_ortho hk0 hj, ite_eq_right hk, mul_zero]

theorem cos_coef (hc : Fast c) (j : ℕ) : coef (cosSum c) j = c j := by
  rw [coef, show (∫ x in (0:ℝ)..1, cosSum c x * cosB j x) = _ from
    (hc.pairing cosB_abs cosB_cont ((cosB_cont j).intervalIntegrable _ _)).tsum_eq.symm, tsum_eq_single j]
  · rw [cosB_ortho, ite_eq_left rfl, mul_one]
  · intro k hk; rw [cosB_ortho, ite_eq_right hk, mul_zero]

/-- The squared distance of a slope to any square integrable function. -/
theorem slope_parseval (hc : Fast c) (hv : MemLp v 2 unitVol) :
    HasSum (fun k : ℕ => (Real.pi * k * c k + ∫ x in (0:ℝ)..1, v x * sinB k x) ^ 2)
      (sqDist (slopeSum c) v) := by
  have hs := FrequencyRule.cont_memLp hc.slope_cont
  refine (sin_parseval (hs.sub hv)).congr_fun fun k => ?_
  have h1 : ∫ x in (0:ℝ)..1, (slopeSum c - v) x * sinB k x =
      (∫ x in (0:ℝ)..1, slopeSum c x * sinB k x) - ∫ x in (0:ℝ)..1, v x * sinB k x := by
    rw [← intervalIntegral.integral_sub (mul_int hs (FrequencyRule.cont_memLp (sinB_cont k)))
      (mul_int hv (FrequencyRule.cont_memLp (sinB_cont k)))]
    exact intervalIntegral.integral_congr fun x _ => by simp only [Pi.sub_apply]; ring
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sinB_zero]
  · rw [h1, hc.slope_coef hk]; ring

theorem slope_energy (hc : Fast c) :
    HasSum (fun k : ℕ => (Real.pi * k) ^ 2 * c k ^ 2) (∫ x in (0:ℝ)..1, slopeSum c x ^ 2) := by
  have h := hc.slope_parseval (v := fun _ => 0) (FrequencyRule.cont_memLp continuous_const)
  simpa only [zero_mul, intervalIntegral.integral_zero, add_zero, sqDist, sub_zero, mul_pow] using h

/-- The squared norm of the derivative of the slope. -/
theorem bend_energy (hc : Fast c) :
    HasSum (fun k : ℕ => (Real.pi * k) ^ 4 * c k ^ 2)
      (∫ x in (0:ℝ)..1, deriv (slopeSum c) x ^ 2) := by
  have hf := hc.shift 2
  rw [funext fun x => (hc.deriv_slope x).deriv]
  refine (parseval hf.cos_cont).congr_fun fun k => ?_
  rw [hf.cos_coef]; ring

end Fast

/-- The squared error of a slope for f in H¹[0,1]. -/
theorem slope_dist {f : ℝ → ℝ} (h : H1Density f) (hs : MemLp (deriv f) 2 unitVol) (hc : Fast c) :
    HasSum (fun k : ℕ => (Real.pi * k) ^ 2 * (c k - coef f k) ^ 2) (sqDist (slopeSum c) (deriv f)) := by
  refine (hc.slope_parseval hs).congr_fun fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sinB_zero]
  · rw [SlopeRule.slope_coef h hk]; ring

end OracleCount.KernelSlope
