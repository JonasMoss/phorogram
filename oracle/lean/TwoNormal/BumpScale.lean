module

public import TwoNormal.Interface
import Mathlib.Tactic

/-!
# The bumps are small with all their derivatives

The bumps have the width `θ = 1 / log n` and the height `1 / √(nθ)`. So the derivative of order `i`
is at most a power of `log n` divided by `√n` (`bumpSum_small`).
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal.Bump
open CantorBins

variable {h : ℝ → ℝ} {K : ℕ} {J : Fin K → Set ℝ} {m r : ℝ}

/-- One bump, with the place `m` and the inverse width `r`. -/
def at' (m r x : ℝ) : ℝ := Bumps.bump ((x - m) * r)

/-- The sum of the bumps. -/
theorem bumpSum_eq (h : ℝ → ℝ) (J : Fin K → Set ℝ) (n : ℕ) (x : ℝ) : bumpSum h J n x =
    ∑ k, h (mid (J k)) / √(n * θ n) * at' (mid (J k)) (h (mid (J k)) / θ n) x := by
  simp only [bumpSum, at', mul_div_assoc]

theorem smooth_at (m r : ℝ) : ContDiff ℝ ∞ (at' m r) :=
  Bumps.bump_smooth.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

theorem bumpSum_smooth (h : ℝ → ℝ) (J : Fin K → Set ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (bumpSum h J n) := by
  rw [funext (bumpSum_eq h J n)]
  exact ContDiff.sum fun k _ => contDiff_const.mul (smooth_at _ _)

/-- Each derivative of the bump is bounded. -/
theorem deriv_bound (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |iteratedDeriv i Bumps.bump x| ≤ B := by
  have h1 : HasCompactSupport Bumps.bump :=
    HasCompactSupport.intro isCompact_Icc fun x hx => Bumps.bump_zero fun h => hx ⟨h.1.le, h.2.le⟩
  have h2 : Continuous (iteratedFDeriv ℝ i Bumps.bump) :=
    Bumps.bump_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (h1.iteratedFDeriv i).exists_bound_of_continuous h2
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun x => ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hB x

theorem deriv_at (i : ℕ) (m r x : ℝ) :
    iteratedDeriv i (at' m r) x = r ^ i * iteratedDeriv i Bumps.bump ((x - m) * r) := by
  have e : at' m r = fun x => (fun y => Bumps.bump (r * y)) (x - m) := by
    funext x; simp only [at', mul_comm]
  have h1 := iteratedDeriv_comp_const_mul (n := i) (f := Bumps.bump)
    (Bumps.bump_smooth.of_le (by exact_mod_cast le_top)) r
  rw [e, congrFun (iteratedDeriv_comp_sub_const i (fun y => Bumps.bump (r * y)) m) x, h1]
  simp only [mul_comm r]

/-- The scale of the derivative of order `i`. -/
theorem scale_small (c : ℝ) (i : ℕ) :
    Tendsto (fun n : ℕ => |c / √(n * θ n)| * |c / θ n| ^ i) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ (2 * i + 1) / x) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2 * i + 1)).tendsto_div_nhds_zero
  have h2 := ((h1.comp tendsto_natCast_atTop_atTop).sqrt).const_mul (|c| ^ (i + 1))
  rw [Real.sqrt_zero, mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos hn'
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Function.comp, θ]
  have e : √(Real.log n ^ (2 * i + 1) / n) = Real.log n ^ i * √(Real.log n / n) := by
    rw [pow_succ, pow_mul', mul_div_assoc, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [e, abs_div, abs_div, abs_of_pos (show 0 < 1 / Real.log n by positivity),
    abs_of_nonneg (Real.sqrt_nonneg _), mul_one_div, one_div, div_inv_eq_mul, mul_pow,
    show Real.log n / n = (n / Real.log n)⁻¹ by rw [inv_div], Real.sqrt_inv]
  ring

/-- **The bumps are small with all their derivatives.** -/
theorem bumpSum_small (h : ℝ → ℝ) (J : Fin K → Set ℝ) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ‖iteratedFDeriv ℝ i (bumpSum h J n) x‖ ≤ ε := by
  obtain ⟨B, hB, hb⟩ := deriv_bound i
  have key : Tendsto (fun n : ℕ => ∑ k, |h (mid (J k)) / √(n * θ n)| *
      |h (mid (J k)) / θ n| ^ i * B) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun k _ => (scale_small (h (mid (J k))) i).mul_const B
    simpa using this
  filter_upwards [key.eventually_le_const hε] with n hn x
  refine le_trans ?_ hn
  have hs (k : Fin K) : ContDiffAt ℝ i (at' (mid (J k)) (h (mid (J k)) / θ n)) x :=
    ((smooth_at _ _).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, funext (bumpSum_eq h J n),
    iteratedDeriv_fun_sum fun k _ => contDiffAt_const.mul (hs k)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [iteratedDeriv_const_mul _ (hs k), deriv_at, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    ← mul_assoc]
  gcongr
  exact hb _

/-! ### The integral -/

theorem at_zero {x : ℝ} (hr : 0 < r) (hx : x ∉ Ioo m (m + 1 / r)) : at' m r x = 0 := by
  refine Bumps.bump_zero fun h => hx ⟨?_, ?_⟩
  · have := pos_of_mul_pos_left h.1 hr.le
    linarith
  · have := (lt_div_iff₀ hr).2 h.2
    linarith

/-- The integral over a set with all of the bump is 0. -/
theorem at_integral {S : Set ℝ} (hr : 0 < r) (hS : Ioo m (m + 1 / r) ⊆ S) :
    ∫ x in S, at' m r x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => at_zero hr fun h => hx (hS h)]
  have h1 : ∫ x, Bumps.bump x = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 1) fun x hx =>
      Bumps.bump_zero fun h => hx ⟨h.1, h.2.le⟩, ← intervalIntegral.integral_of_le zero_le_one,
      Bumps.bump_integral]
  have h2 : ∫ x, at' m r x = ∫ x, Bumps.bump (x * r) :=
    integral_sub_right_eq_self (fun x => Bumps.bump (x * r)) m
  rw [h2, Measure.integral_comp_mul_right, h1, smul_zero]

end TwoNormal.Bump
