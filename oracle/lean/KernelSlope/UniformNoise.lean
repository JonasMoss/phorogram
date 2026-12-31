module
public import KernelSlope.UniformCenter
public import KernelSlope.UniformOscillation
public import KernelSlope.UniformScoreBound
import Mathlib.Tactic

/-! # Uniform fluctuations of the reflected kernel derivative

For oracle/notes/ratio-one-general.md, §1. The fluctuation about
the mean is small over the entire closed interval, including both
reflection points.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot

theorem uniform_noise {f : ℝ → ℝ} {b : ℕ → ℝ} (h : H1Density f)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
      (iidLaw (densLaw f) n).real bad ≤ 4/(n:ℝ) ∧
      ∀ X ∉ bad, ∀ x ∈ Icc (0:ℝ) 1,
        |deriv (kernelPilot (b n) X) x - slopeSum (meanCoef f (b n)) x| ≤ ε := by
  have := h.prob
  obtain ⟨C,hC,hY⟩ := uniform_score h
  have hl {r : ℝ} (hr : 0 < r) {n : ℕ} (X : Fin n → ℝ) (x y : ℝ) :
      |centeredScore (densLaw f) (slopeScore r) X x -
        centeredScore (densLaw f) (slopeScore r) X y| ≤ 128/r^3*|x-y| := by
    rw [centeredScore_eq_noise h hr,centeredScore_eq_noise h hr]
    exact noise_spatial h hr X x y
  filter_upwards [hb.eventually self_mem_nhdsWithin,
    uniform_tests (Y := slopeScore) hC (by norm_num : (0:ℝ) < 128) hY hl hb hnb he] with n hp hn
  change 0 < b n at hp
  obtain ⟨bad,hm,hp',hw⟩ := hn
  refine ⟨bad,hm,hp',?_⟩
  intro X hx x ht
  simpa only [centeredScore,slope_score_average hp,slope_score_integral h hp] using hw X hx x ht

end OracleCount.KernelSlope
