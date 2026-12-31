module
public import GridCounts.LocalShiftCopies
public import KernelPilot.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The Gaussian slope score in a pair of windows

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The score at x
has an arbitrary measurable cutoff χ bounded by one and vanishing
on the other window. No independence between a pilot and the
inside observations is assumed.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {P : Measure ℝ} [IsProbabilityMeasure P] {A B : Set ℝ}
  {χ : ℝ → ℝ} {n : ℕ} {x b R T M : ℝ}

def localGaussianScore (χ : ℝ → ℝ) (b x t : ℝ) : ℝ :=
  χ t * deriv (gaussKernel 1) ((x-t)/b)

theorem localGaussianScore_eq (χ : ℝ → ℝ) (b x t : ℝ) :
    localGaussianScore χ b x t = χ t * (-((x-t)/b) * gaussKernel 1 ((x-t)/b)) := by
  have hd (z : ℝ) : HasDerivAt (gaussKernel 1) (-z * gaussKernel 1 z) z := by
    have h1 := (((((hasDerivAt_id' z).div_const 1).pow 2).neg.div_const 2).exp).div_const
      (1 * √(2 * Real.pi))
    exact h1.congr_deriv (by simp only [Pi.neg_apply,Pi.pow_apply,gaussKernel]; ring)
  rw [localGaussianScore,(hd _).deriv]

theorem measurable_localGaussianScore (hχ : Measurable χ) (b x : ℝ) :
    Measurable (localGaussianScore χ b x) := by
  rw [show localGaussianScore χ b x =
      fun t => χ t * (-((x-t)/b) * gaussKernel 1 ((x-t)/b)) from
    funext (localGaussianScore_eq χ b x)]
  have := gaussKernel_continuous 1
  fun_prop

theorem localGaussianScore_le (hr : 0 ≤ R) (ht : 0 < T) (hb : 0 < b) (hχ : ∀ t, |χ t| ≤ 1)
    (hB : ∀ t ∈ B, χ t = 0) (hx : ∀ t ∈ A, |x-t| ≤ R/T) (t : ℝ) (h : t ∈ A ∪ B) :
    |localGaussianScore χ b x t| ≤ R/(T*b) := by
  rw [localGaussianScore_eq]
  rcases h with ha|hb'
  · have hg : gaussKernel 1 ((x-t)/b) ≤ 1 := by
      refine (gaussKernel_le zero_le_one _).trans ?_
      rw [one_mul,div_le_one (by positivity)]
      exact Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    rw [abs_mul,abs_mul,abs_neg,abs_div,abs_of_pos hb,
      abs_of_nonneg (gaussKernel_nonneg zero_le_one _)]
    exact (mul_le_mul (hχ t)
      (mul_le_mul (div_le_div_of_nonneg_right (hx t ha) hb.le) hg
        (gaussKernel_nonneg zero_le_one _) (by positivity))
      (mul_nonneg (by positivity) (gaussKernel_nonneg zero_le_one _)) zero_le_one).trans_eq (by ring)
  · rw [hB t hb',zero_mul,abs_zero]
    positivity

theorem gaussian_inside_copy_sq (ht : 0 < T) (hc : T^3 = (n:ℝ)) (hb : 0 < b) (hr : 0 ≤ R)
    (ha : MeasurableSet A) (hb' : MeasurableSet B) (hm : P.real (A ∪ B) ≤ M*R/T)
    (hmχ : Measurable χ) (hχ : ∀ t, |χ t| ≤ 1)
    (hB : ∀ t ∈ B, χ t = 0) (hx : ∀ t ∈ A, |x-t| ≤ R/T) :
    let S := @insideSlope (A ∪ B) (localGaussianScore χ b x) b n
    (∫ w, (S w.1 - S w.2)^2 ∂(iidLaw P n).prod (iidLaw P n)) ≤
      2*M*R^3 / ((n:ℝ)*b^3)^2 := by
  have h := localGaussianScore_le hr ht hb hχ hB hx
  simpa using inside_slope_copy_sq ht hc hb hr zero_le_one (ha.union hb') hm
    (measurable_localGaussianScore hmχ b x) (by simpa using h)

end OracleCount.GridCone
