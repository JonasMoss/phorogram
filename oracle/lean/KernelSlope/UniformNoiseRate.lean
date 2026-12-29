module
public import KernelSlope.UniformNoise
public import KernelSlope.UniformRateScale
import Mathlib.Tactic

/-! # The uniform stochastic error of the reflected slope

For oracle/notes/ratio-one-general.md, §1. Use the explicit
exponent for the centered derivative at the n+1 mesh points.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot Real

theorem uniform_noise_rate {f : ℝ → ℝ} {b : ℕ → ℝ} (h : H1Density f)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 4/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ x ∈ Icc (0:ℝ) 1,
          |deriv (kernelPilot (b n) X) x - slopeSum (meanCoef f (b n)) x| ≤
            D * √(log (n:ℝ)/((n:ℝ)*b n^3)) := by
  have := h.prob
  obtain ⟨C,hC,hY⟩ := uniform_score h
  refine ⟨4*√(2*(C+1)),by positivity,?_⟩
  filter_upwards [slope_rate_scale (show 1 ≤ C+1 by linarith) hb hnb] with n hn
  obtain ⟨hn,hp,h1,hV,hu,hu',hw,hp'⟩ := hn
  let u := √(2*(C+1)) * √(log (n:ℝ)/((n:ℝ)*b n^3))
  let V := (C+1)/b n^3
  have hv : C/b n^3 ≤ V := div_le_div_of_nonneg_right (by linarith) (by positivity)
  let Z := centeredScore (densLaw f) (slopeScore (b n)) (n := n)
  have hfix (x : ℝ) : (iidLaw (densLaw f) n).real {X | 4*u/2 < |Z X x|} ≤
      2 * exp (-(u*(2*u-u))*n/V) := by
    obtain ⟨hy,ha,hs⟩ := hY hp h1 x
    rw [show 4*u/2 = 2*u by ring]
    exact uniform_tail_bound hn hV hy (fun t => (ha t).trans hv) (hs.trans hv) hu hu' (2*u)
  have hm (x : ℝ) : Measurable fun X => Z X x := by
    have hy := (hY hp h1 x).1
    unfold Z centeredScore
    fun_prop
  have hl (X : Fin n → ℝ) (x y : ℝ) : |Z X x-Z X y| ≤ 128/b n^3*|x-y| := by
    unfold Z
    rw [centeredScore_eq_noise h hp,centeredScore_eq_noise h hp]
    exact noise_spatial h hp X x y
  have hw' : 128/b n^3*(1/(n:ℝ)) ≤ 4*u/2 := hw.trans_eq (by unfold u; ring)
  obtain ⟨bad,hme,hprob,he⟩ := slope_mesh_union hn (by positivity) hw' hl hm hfix
  refine ⟨bad,hme,hprob.trans hp',?_⟩
  intro X hx x ht
  rw [mul_assoc]
  simpa only [Z,u,centeredScore,slope_score_average hp,slope_score_integral h hp] using he X hx x ht

end OracleCount.KernelSlope
