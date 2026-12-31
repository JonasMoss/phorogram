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

theorem uniform_tests_rate {P : Measure ℝ} [IsProbabilityMeasure P] {b : ℕ → ℝ}
    {Y : ℝ → ℝ → ℝ → ℝ} {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hY : ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ x : ℝ, Continuous (Y r x) ∧
      (∀ t, |Y r x t| ≤ C/r^3) ∧ (∫ t, (Y r x t)^2 ∂P) ≤ C/r^3)
    (hl : ∀ {r : ℝ}, 0 < r → ∀ {n : ℕ} (X : Fin n → ℝ) (x y : ℝ),
      |centeredScore P (Y r) X x - centeredScore P (Y r) X y| ≤ D/r^3*|x-y|)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw P n).real bad ≤ 4/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ x ∈ Icc (0:ℝ) 1, |centeredScore P (Y (b n)) X x| ≤
          K * √(log (n:ℝ)/((n:ℝ)*b n^3)) := by
  refine ⟨4*√(2*(C+1)),by positivity,?_⟩
  filter_upwards [score_rate_scale (show 1 ≤ C+1 by linarith) hD hb hnb] with n hn
  obtain ⟨hn,hp,h1,hV,hu,hu',hw,hp'⟩ := hn
  let u := √(2*(C+1)) * √(log (n:ℝ)/((n:ℝ)*b n^3))
  let V := (C+1)/b n^3
  have hv : C/b n^3 ≤ V := div_le_div_of_nonneg_right (by linarith) (by positivity)
  let Z := centeredScore P (Y (b n)) (n := n)
  have hfix (x : ℝ) : (iidLaw P n).real {X | 4*u/2 < |Z X x|} ≤
      2 * exp (-(u*(2*u-u))*n/V) := by
    obtain ⟨hy,ha,hs⟩ := hY hp h1 x
    rw [show 4*u/2 = 2*u by ring]
    exact uniform_tail_bound hn hV hy (fun t => (ha t).trans hv) (hs.trans hv) hu hu' (2*u)
  have hm (x : ℝ) : Measurable fun X => Z X x := by
    have hy := (hY hp h1 x).1
    unfold Z centeredScore
    fun_prop
  have hw' : D/b n^3*(1/(n:ℝ)) ≤ 4*u/2 := hw.trans_eq (by unfold u; ring)
  obtain ⟨bad,hme,hprob,he⟩ := slope_mesh_union hn (by positivity) hw' (hl hp) hm hfix
  refine ⟨bad,hme,hprob.trans hp',?_⟩
  intro X hx x ht
  rw [mul_assoc]
  exact he X hx x ht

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
  have hl {r : ℝ} (hr : 0 < r) {n : ℕ} (X : Fin n → ℝ) (x y : ℝ) :
      |centeredScore (densLaw f) (slopeScore r) X x -
        centeredScore (densLaw f) (slopeScore r) X y| ≤ 128/r^3*|x-y| := by
    rw [centeredScore_eq_noise h hr,centeredScore_eq_noise h hr]
    exact noise_spatial h hr X x y
  obtain ⟨D,hD,hd⟩ := uniform_tests_rate (Y := slopeScore) hC
    (by norm_num : (0:ℝ) < 128) hY hl hb hnb
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,hb.eventually self_mem_nhdsWithin] with n hn hp
  change 0 < b n at hp
  obtain ⟨bad,hm,hprob,he⟩ := hn
  refine ⟨bad,hm,hprob,?_⟩
  intro X hx x ht
  simpa only [centeredScore,slope_score_average hp,slope_score_integral h hp] using he X hx x ht

end OracleCount.KernelSlope
