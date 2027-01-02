module
public import KernelSlope.OscCenter
public import KernelSlope.OscScoreBound
public import KernelSlope.OscSpatial
public import KernelSlope.UniformNoiseRate
import Mathlib.Tactic

/-! # Simultaneous fluctuations of the second derivative

For oracle/notes/ratio-one-general.md, §1, (1.1). Apply the slope
concentration theorem to the second derivative multiplied by b.
The estimate allows n b⁵ to stay bounded or even tend to zero.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open Real

theorem bend_noise_rate {f : ℝ → ℝ} {b : ℕ → ℝ} (h : H1Density f)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 4/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ x ∈ Icc (0:ℝ) 1, |deriv (slopeSum (noiseCoef f (b n) X)) x| ≤
          D * √(log (n:ℝ)/((n:ℝ)*b n^5)) := by
  have := h.prob
  obtain ⟨C,hC,hY⟩ := bend_score_bound h
  have hw := uniform_tests_rate (P := densLaw f) (Y := fun r x t => r * bendScore r x t)
    hC (by norm_num : (0:ℝ) < 128)
    (fun hr h1 x => ⟨(bendScore_cont hr x).const_mul _,hY hr h1 x⟩)
    (by
      intro r hr n X x y
      rw [centered_bend h hr,centered_bend h hr]
      exact bend_spatial_le h hr X x y) hb hnb
  obtain ⟨D,hD,hd⟩ := hw
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,hb.eventually self_mem_nhdsWithin] with n hn hp
  change 0 < b n at hp
  obtain ⟨bad,hm,hprob,he⟩ := hn
  refine ⟨bad,hm,hprob,?_⟩
  intro X hx x ht
  have hh := he X hx x ht
  rw [centered_bend h hp,abs_mul,abs_of_pos hp] at hh
  have heq : log (n:ℝ)/((n:ℝ)*b n^3) =
      b n^2 * (log (n:ℝ)/((n:ℝ)*b n^5)) := by
    rw [show (n:ℝ)*b n^5 = (n:ℝ)*b n^3*b n^2 by ring,← div_div _ _ (b n^2),
      mul_div_cancel₀ _ (by positivity : b n^2 ≠ 0)]
  rw [heq,sqrt_mul (sq_nonneg _),sqrt_sq hp.le,mul_left_comm D] at hh
  exact (mul_le_mul_iff_right₀ hp).mp hh

end OracleCount.KernelSlope
