module

public import TailCounts.Family
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smoothness, monotonicity and H¹ for the densities g(log s)/(sZ)

If |g'| ≤ C g on [e,∞), then |f'| ≤ (C+1) f, so f' inherits square integrability from f. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace OracleCount

/-- Continuously differentiable, with f and f' square integrable. This is stronger than membership
in H¹(ℝ), see `ClassicalH1.ftc`. -/
structure ClassicalH1 (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  sq : MemLp f 2 volume
  deriv_sq : MemLp (deriv f) 2 volume

/-- f is the integral of its derivative, hence absolutely continuous on bounded intervals. -/
theorem ClassicalH1.ftc {f : ℝ → ℝ} (h : ClassicalH1 f) (x y : ℝ) :
    f y - f x = ∫ t in x..y, deriv f t := by
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (h.smooth.differentiable one_ne_zero) t)
    ((h.smooth.continuous_deriv le_rfl).intervalIntegrable _ _)]

theorem SquareDensity.memLp {f : ℝ → ℝ} (h : SquareDensity f) : MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq h.integrable.aestronglyMeasurable).mpr h.sq

variable {g g' Ψ : ℝ → ℝ} {C : ℝ}

theorem tailDensity_even (g : ℝ → ℝ) (x : ℝ) : tailDensity g (-x) = tailDensity g x := by
  unfold tailDensity; rw [TailGen.raw_even]

theorem one_le_smoothAbs (x : ℝ) : 1 ≤ smoothAbs x :=
  (Real.one_le_exp (Real.exp_pos 1).le).trans (smoothAbs_ge x)

theorem smoothAbs_contDiff {m : WithTop ℕ∞} : ContDiff ℝ m smoothAbs := by
  unfold smoothAbs
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity

/-- A smooth, positive, symmetric square-integrable probability density in H¹(ℝ), strictly decreasing
on [0,∞). -/
structure NiceDensity (f : ℝ → ℝ) : Prop where
  density : SquareDensity f
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  h1 : ClassicalH1 f
  pos : ∀ x, 0 < f x
  even : ∀ x, f (-x) = f x
  anti : StrictAntiOn f (Ici 0)

namespace TailGen

theorem pos_density (h : TailGen g Ψ) (x : ℝ) : 0 < tailDensity g x :=
  div_pos (h.raw_pos x) h.norm_pos

theorem strictAnti (h : TailGen g Ψ) : StrictAntiOn (tailDensity g) (Ici 0) := by
  intro x hx y _ hxy
  have hx : 0 ≤ x := hx
  refine div_lt_div_of_pos_right ?_ h.norm_pos
  have hs : smoothAbs x < smoothAbs y := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have h1 := h.anti (log_smoothAbs_ge x) (log_smoothAbs_ge y) (Real.log_le_log (smoothAbs_pos x) hs.le)
  exact div_lt_div₀' h1 hs (h.pos _ (log_smoothAbs_ge x)) (smoothAbs_pos x)

theorem contDiff (_h : TailGen g Ψ) {m : WithTop ℕ∞} (hg : ∀ y ≥ Real.exp 1, ContDiffAt ℝ m g y) :
    ContDiff ℝ m (tailDensity g) := by
  have h1 : ContDiff ℝ m fun x => Real.log (smoothAbs x) :=
    smoothAbs_contDiff.log fun x => (smoothAbs_pos x).ne'
  have h2 : ContDiff ℝ m fun x => g (Real.log (smoothAbs x)) :=
    contDiff_iff_contDiffAt.mpr fun x => (hg _ (log_smoothAbs_ge x)).comp x h1.contDiffAt
  exact (h2.div smoothAbs_contDiff fun x => (smoothAbs_pos x).ne').div_const _

theorem hasDerivAt_density (_h : TailGen g Ψ) (hd : ∀ y ≥ Real.exp 1, HasDerivAt g (g' y) y) (x : ℝ) :
    HasDerivAt (tailDensity g) ((g' (Real.log (smoothAbs x)) - g (Real.log (smoothAbs x))) *
      (x / smoothAbs x) / smoothAbs x ^ 2 / ∫ t, rawTail g t) x := by
  have hs := smoothAbs_pos x
  have h1 := (hasDerivAt_smoothAbs x).log hs.ne'
  have h2 := ((hd _ (log_smoothAbs_ge x)).comp x h1).div (hasDerivAt_smoothAbs x) hs.ne'
  refine (h2.div_const (∫ t, rawTail g t)).congr_deriv ?_
  congr 2
  simp only [Function.comp]
  field_simp

/-- **Square integrable derivative.** -/
theorem classicalH1 (h : TailGen g Ψ) (hd : ∀ y ≥ Real.exp 1, HasDerivAt g (g' y) y)
    (hc : ContinuousOn g' (Ici (Real.exp 1))) (hC : ∀ y ≥ Real.exp 1, |g' y| ≤ C * g y) :
    ClassicalH1 (tailDensity g) := by
  have hderiv : _root_.deriv (tailDensity g) = fun x => (g' (Real.log (smoothAbs x)) -
      g (Real.log (smoothAbs x))) * (x / smoothAbs x) / smoothAbs x ^ 2 / ∫ t, rawTail g t :=
    funext fun x => (h.hasDerivAt_density hd x).deriv
  have hl : Continuous fun x => Real.log (smoothAbs x) :=
    continuous_smoothAbs.log fun x => (smoothAbs_pos x).ne'
  have hcont : Continuous (_root_.deriv (tailDensity g)) := by
    rw [hderiv]
    have a1 := hc.comp_continuous hl log_smoothAbs_ge
    have a2 := h.cont.comp_continuous hl log_smoothAbs_ge
    exact (((a1.sub a2).mul (continuous_id.div continuous_smoothAbs fun x => (smoothAbs_pos x).ne')).div
      (continuous_smoothAbs.pow 2) fun x => (pow_pos (smoothAbs_pos x) 2).ne').div_const _
  refine ⟨contDiff_one_iff_deriv.mpr
    ⟨fun x => (h.hasDerivAt_density hd x).differentiableAt, hcont⟩, h.density.memLp, ?_⟩
  refine h.density.memLp.of_le_mul (c := C + 1) hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hs := smoothAbs_pos x
  have hs1 := one_le_smoothAbs x
  have hZ := h.norm_pos
  have hu := log_smoothAbs_ge x
  have hg := h.pos _ hu
  have hCu := hC _ hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (h.pos_density x), hderiv]
  simp only
  rw [abs_div, abs_of_pos hZ, abs_div, abs_mul, abs_of_pos (pow_pos hs 2), tailDensity, rawTail,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  have b1 : |x / smoothAbs x| ≤ 1 := by
    rw [abs_div, abs_of_pos hs]; exact (div_le_one hs).mpr (abs_le_smoothAbs x)
  have b2 : |g' (Real.log (smoothAbs x)) - g (Real.log (smoothAbs x))| ≤
      (C + 1) * g (Real.log (smoothAbs x)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hg]; linarith
  have b3 := mul_le_mul b2 b1 (abs_nonneg _) ((abs_nonneg _).trans b2)
  rw [mul_one] at b3
  rw [← mul_div_assoc]
  exact div_le_div₀ ((abs_nonneg _).trans b2) b3 hs (by nlinarith)

theorem nice (h : TailGen g Ψ) (hs : ∀ m : ℕ, ∀ y ≥ Real.exp 1, ContDiffAt ℝ m g y)
    (hd : ∀ y ≥ Real.exp 1, HasDerivAt g (g' y) y)
    (hc : ContinuousOn g' (Ici (Real.exp 1))) (hC : ∀ y ≥ Real.exp 1, |g' y| ≤ C * g y) :
    NiceDensity (tailDensity g) :=
  ⟨h.density, contDiff_infty.mpr fun m => h.contDiff (hs m), h.classicalH1 hd hc hC, h.pos_density,
    tailDensity_even g, h.strictAnti⟩

end TailGen
end OracleCount
