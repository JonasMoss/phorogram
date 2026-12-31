module

public import StringLines.Pick
public import StringSlope.One
import Mathlib.Tactic

/-! # The limits for the risk of the pilot

`scale` is the length (log n/n)^{1/3} of the bins, `avgScale` the error of an average of k bins.
`Window`: the conditions on the number k of bins and the greatest length lam of a block. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString

variable {f : ℝ → ℝ} {k : ℕ → ℕ} {r0 s : ℝ} {a : ℕ → ℝ}

/-! ### Limits -/

theorem rpow_zero (hs : 0 < s) (h : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => a n ^ s) atTop (𝓝 0) := by
  have := h.rpow_const (.inr hs.le); rwa [Real.zero_rpow hs.ne'] at this

/-- The length scale (log n/n)^{1/3} of a bin. -/
def scale (n : ℕ) : ℝ := (Real.log n/n)^(1/3:ℝ)

theorem scale_cube (n : ℕ) : scale n^3 = Real.log n/n := by
  have : 0 ≤ Real.log n/n := div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul this]; norm_num

theorem scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  Real.rpow_nonneg (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)) _

theorem scale_sq : Tendsto (fun n : ℕ => scale n^2 * √n) atTop (𝓝 0) := by
  refine (rpow_zero (s := 1/6) (by norm_num) (log_pow_div 4)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_natCast_nonneg n
  refine (pow_left_inj₀ (by positivity) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (show 6 ≠ 0 by norm_num)).mp ?_
  calc ((Real.log n^4/n)^(1/6:ℝ))^6 = Real.log n^4/n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ = (scale n^3)^4 * (√(n:ℝ)^2)^3 := by
        rw [scale_cube, Real.sq_sqrt hn0.le]; field_simp
    _ = _ := by ring

theorem rate_split {n : ℕ} (hn : 0 < n) : (n:ℝ)^(2/3:ℝ)/n = (n:ℝ)^(-(1/3):ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  nth_rw 2 [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_sub hn0]; norm_num

theorem window_log (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n^3) atTop atTop) :
    Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ hk1
  filter_upwards [log_top.eventually_ge_atTop 1] with n hl
  have : Real.log n ≤ Real.log n^3 := le_self_pow₀ hl (by norm_num)
  gcongr

/-- The error scale of an average. -/
def avgScale (C : ℝ) (k : ℕ → ℕ) (n : ℕ) : ℝ := (C*(Real.log n^3/((n:ℝ)^2*k n)))^(1/6:ℝ)

theorem avgScale_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ avgScale C k n := by
  have := Real.log_natCast_nonneg n
  unfold avgScale; positivity

theorem avgScale_pow {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    C*(Real.log n^3/((n:ℝ)^2*k n)) = avgScale C k n^6 := by
  have := Real.log_natCast_nonneg n
  unfold avgScale
  rw [← Real.rpow_natCast (_ ^ (1/6:ℝ)), ← Real.rpow_mul (by positivity)]; norm_num

theorem avgScale_lim {C : ℝ} (hC : 0 ≤ C)
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n^3) atTop atTop) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * avgScale C k n^2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => C*(Real.log n^3/k n)) atTop (𝓝 0) := by
    have := (hk1.inv_tendsto_atTop.congr fun n => inv_div _ _).const_mul C
    rwa [mul_zero] at this
  refine (rpow_zero (s := 1/3) (by norm_num) h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_natCast_nonneg n
  refine (pow_left_inj₀ (by positivity) (by positivity) (show 3 ≠ 0 by norm_num)).mp ?_
  calc ((C*(Real.log n^3/k n))^(1/3:ℝ))^3 = C*(Real.log n^3/k n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ = (n:ℝ)^2 * (C*(Real.log n^3/((n:ℝ)^2*k n))) := by
        rcases Nat.eq_zero_or_pos (k n) with h | h
        · simp [h]
        · field_simp
    _ = ((n:ℝ)^(2/3:ℝ))^3 * avgScale C k n^6 := by
        rw [avgScale_pow hC, ← Real.rpow_natCast ((n:ℝ)^(2/3:ℝ)), ← Real.rpow_mul hn0.le]; norm_num
    _ = _ := by ring

/-- If n^{2/3} a³ → 0 then a → 0. -/
theorem of_cube (h0 : ∀ n, 0 ≤ a n) (h : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * a n^3) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => a n^3) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => pow_nonneg (h0 n) 3) ?_ h
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_left (pow_nonneg (h0 n) 3)
      (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  refine (rpow_zero (s := 1/3) (by norm_num) h1).congr fun n => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 n)]; norm_num

/-- The conditions on k and lam: k is of larger order than (log n)³, and lam lies between k bins and
n^{-2/9}. -/
structure Window (k : ℕ → ℕ) (lam : ℕ → ℝ) : Prop where
  many : Tendsto (fun n => (k n : ℝ) / Real.log n^3) atTop atTop
  pos : ∀ n, 0 < lam n
  long : Tendsto (fun n => k n * (Real.log n/n)^(1/3:ℝ) / lam n) atTop (𝓝 0)
  small : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * lam n^3) atTop (𝓝 0)

theorem Window.lam_zero {lam : ℕ → ℝ} (h : Window k lam) : Tendsto lam atTop (𝓝 0) :=
  of_cube (fun n => (h.pos n).le) h.small

theorem Window.ratio {lam : ℕ → ℝ} (h : Window k lam) :
    Tendsto (fun n => (k n + 4) * scale n / lam n) atTop (𝓝 0) := by
  have h1 := h.long.const_mul 5
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun n => by
    have := scale_nonneg n; have := h.pos n; positivity) ?_ h1
  filter_upwards [(window_log h.many).eventually_ge_atTop 1, log_top.eventually_ge_atTop 1]
    with n h2 hl
  rw [le_div_iff₀ (by linarith)] at h2
  have := h.pos n
  rw [← mul_div_assoc, ← mul_assoc]
  change _ ≤ 5 * (k n:ℝ) * scale n / lam n
  have := scale_nonneg n
  gcongr; linarith

theorem Window.block {lam : ℕ → ℝ} (h : Window k lam) :
    Tendsto (fun n => (k n + 4) * scale n) atTop (𝓝 0) := by
  have h1 := h.ratio.mul h.lam_zero
  rw [mul_zero] at h1
  exact h1.congr fun n => div_mul_cancel₀ _ (h.pos n).ne'

theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  rpow_zero (by norm_num) (by simpa using log_pow_div 1)

theorem root_zero (r0 : ℝ) : Tendsto (fun n : ℕ => √(2*(r0/√n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => r0/√(n:ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop r0
  exact sqrt_tendsto (by simpa using h1.const_mul 2)

/-- The radius r/√n is allowed. -/
theorem radius_root (hr0 : 0 < r0) : Radius fun n => r0/√n where
  large := by
    have h := ((tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hr0
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    rw [Real.sqrt_eq_rpow, mul_div_assoc', mul_comm _ r0, mul_div_assoc, ← Real.rpow_sub hn0]
    norm_num
  small := ⟨r0, .of_forall fun n => by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]⟩

end OracleCount.StringLines
