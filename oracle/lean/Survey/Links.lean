import Survey.Basic
import FactorFour.Defs
import Greedy.GrownTheorem
import Greedy.RateSlope
import Uniform.Holder
import Intrinsic.Rates
import RegularSecond.GoalsUnit
import TameBins.Defs
import TautString.Risk
import JumpRisk.Interface
import HalfRisk.Rule

/-! # Other names in the libraries

The libraries were written one at a time, and several of them define their own density, sample law and loss. This file
connects them to `Survey/Basic.lean`. No statement of the survey needs it. It is for a reader who goes from the survey
to a library.

On [0,1] every density that is C¹ and positive, has a Hölder continuous derivative, or is Lipschitz, is a density of the
survey, which is in H¹. And every density of the survey has bounded variation. -/

open MeasureTheory Set
open OracleCount
noncomputable section
namespace Survey
variable {f g : ℝ → ℝ} {n : ℕ}

/-! ## Densities on [0,1] -/

/-- A nonnegative function with mass 1 that is the integral of a square integrable g is a density of the survey. -/
theorem density_of_slope (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1)))
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, g t) : Density f := by
  obtain ⟨h2, h3⟩ := h1_iff.mpr ⟨g,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hg.integrable one_le_two),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg.integrable_sq, h⟩
  exact ⟨h0, h1, h2, h3⟩

/-- `FactorFour.Density` and `GrownTree.SmoothDensity` are one definition: C¹ and positive on [0,1]. -/
theorem smooth_iff : FactorFour.Density f ↔ GrownTree.SmoothDensity f :=
  ⟨fun h => ⟨h.smooth, h.pos, h.mass⟩, fun h => ⟨h.smooth, h.pos, h.mass⟩⟩

theorem density_smooth (h : FactorFour.Density f) : Density f := density_iff.mpr (smooth_iff.mp h).h1

theorem density_lipschitz {L : ℝ} (h : _root_.GreedyStuck.LipDensity f L) : Density f := density_iff.mpr h.h1

theorem density_holder {α L : ℝ} (h : Uniform.HolderDensity α L f g) : Density f := density_iff.mpr h.h1

theorem density_intrinsic (h : _root_.OracleCount.Intrinsic.Dyadic.Density f g) : Density f :=
  density_of_slope h.pos h.mass h.deriv fun x hx => by linarith [h.ftc 0 x le_rfl hx.1 hx.2]

/-- The class of the regular grids on [0,1] leaves out the uniform density. -/
theorem density_unit (h : RegularSecond.UnitH1 f g) : Density f ∧ NotUniform f := by
  have hd : Density f := density_of_slope (fun x _ => h.nonneg x) h.mass
    (by rw [restrict_Ioc_eq_restrict_Icc]; exact h.slope) h.ftc
  refine ⟨hd, notUniform_iff.mpr fun h1 => ?_⟩
  have hi : IntegrableOn g (Icc 0 1) := h.slope.integrable one_le_two
  have hz : ∀ᵐ x : ℝ, x ∈ uIoc (0:ℝ) 1 → g x = 0 := by
    have h2 := ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi).ae_hasDerivAt_integral
    have h3 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h2, h3] with x hx hx1 hx'
    rw [uIoc_of_le zero_le_one] at hx'
    have h4 := hx (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx') 0 (by simp)
    refine h4.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hx'.1 (hx'.2.lt_of_ne hx1)] with y hy
    have h5 := h.ftc y (Ioo_subset_Icc_self hy)
    rw [h1 y (Ioo_subset_Icc_self hy), h1 0 (by simp)] at h5
    linarith
  have h6 : ∫ x in (0:ℝ)..1, g x ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (hz.mono fun x hx h => by simp [hx h])]
    simp
  exact absurd h.nonuniform (by rw [h6]; exact lt_irrefl _)

theorem density_variation (h : Density f) : JumpRisk.BVDensity f := by
  refine ⟨?_, h.nonneg, h.mass⟩
  have := h.smooth.boundedVariationOn
  rwa [uIcc_of_le zero_le_one] at this

/-- The two structures with the name `HalfH1` are one definition. -/
theorem half_iff : HalfRisk.HalfH1 f ↔ KernelCv.HalfH1 f :=
  ⟨fun h => h.kernelCv, fun h => ⟨h.nonneg, h.ac, h.total, h.sq, h.deriv_sq⟩⟩

/-! ## Sample laws -/

/-- Three libraries use the law on ℝ with density f. They agree with each other, -/
theorem samples_line (f : ℝ → ℝ) (n : ℕ) : FreeCuts.sampleLaw f n = RegularSecond.sampleLaw f n ∧
    TameBins.samples f n = RegularSecond.sampleLaw f n := ⟨rfl, rfl⟩

/-- and with the survey if f vanishes outside [0,1], which those libraries assume on [0,1]. -/
theorem samples_zero (h : ∀ x ∉ Icc (0:ℝ) 1, f x = 0) (n : ℕ) : samples f n = RegularSecond.sampleLaw f n := by
  have h1 : law (Icc 0 1) f = volume.withDensity fun x => ENNReal.ofReal (f x) := by
    rw [law, ← withDensity_indicator measurableSet_Icc]
    congr 1
    funext x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, h x hx, ENNReal.ofReal_zero]
  simp only [samples, RegularSecond.sampleLaw, h1]

/-! ## Losses -/

/-- The squared distance has three more names on [0,1]. -/
theorem loss_names (f h : ℝ → ℝ) : GeneralPilot.sqDist h f = loss f h ∧ FactorFour.loss f h = loss f h ∧
    TautString.lossOf f h = loss f h := ⟨rfl, rfl, rfl⟩

/-- The loss of `FreeCuts` leaves out ∫ f². On one bin it is ∫ (a - f)² - ∫ f², with a the height. -/
theorem loss_cuts (hf : Continuous f) (p q : FreeCuts.Knot) : FreeCuts.binLoss f n p q =
    (∫ x in p.1..q.1, (FreeCuts.height n p q - f x)^2) - ∫ x in p.1..q.1, f x^2 := by
  have h (x : ℝ) : (FreeCuts.height n p q - f x)^2 =
      FreeCuts.height n p q ^ 2 - 2 * FreeCuts.height n p q * f x + f x^2 := by ring
  simp only [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, FreeCuts.binLoss, smul_eq_mul]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end Survey
