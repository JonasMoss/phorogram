module
public import KernelSlope.OscMean
public import KernelSlope.OscNoise
public import KernelSlope.UniformDensity
import Mathlib.Tactic

/-! # Oscillation of the reflected pilot slope

For oracle/notes/ratio-one-general.md, §1, (1.1). A single
exceptional set works for every pair of points in the strip,
so it works simultaneously for all windows of all lengths.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open scoped NNReal
open Real

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
  {L : ℝ≥0} {b : ℕ → ℝ} {s : ℝ}

theorem kernel_second_deriv (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 4/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ x ∈ Icc s (1-s), ‖deriv (deriv (kernelPilot (b n) X)) x‖ ≤
          C * (1 + √(log (n:ℝ)/((n:ℝ)*b n^5))) := by
  have h := smooth_h1_density hf hp
  obtain ⟨A,hA,ha⟩ := mean_bend_bound h hf hl hs
  obtain ⟨D,hD,hd⟩ := bend_noise_rate h hb hnb
  refine ⟨max A D,le_max_of_le_left hA,?_⟩
  filter_upwards [hd,hb.eventually self_mem_nhdsWithin,
    (hb.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)] with n hn hpos hlt
  change 0 < b n at hpos
  change b n < 1 at hlt
  obtain ⟨bad,hm,hprob,hw⟩ := hn
  refine ⟨bad,hm,hprob,?_⟩
  intro X hx x ht
  have ht' : x ∈ Icc (0:ℝ) 1 := ⟨hs.le.trans ht.1,ht.2.trans (sub_le_self 1 hs.le)⟩
  rw [bend_split h hpos,mul_add,mul_one]
  refine (norm_add_le _ _).trans (add_le_add ((ha hpos hlt.le x ht).trans (le_max_left _ _)) ?_)
  rw [Real.norm_eq_abs]
  exact (hw X hx x ht').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))

/-- Estimate (1.1), with T denoting the conversion to natural units. -/
theorem kernel_oscillation (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 4/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ {R T : ℝ}, 0 < T → ∀ x ∈ Icc s (1-s), ∀ y ∈ Icc s (1-s),
          T*|x-y| ≤ 2*R → |deriv (kernelPilot (b n) X) x - deriv (kernelPilot (b n) X) y| ≤
            2*R*C * (1/T + √(log (n:ℝ)/((n:ℝ)*b n^5))/T) := by
  obtain ⟨C,hC,hw⟩ := kernel_second_deriv hf hp hl hb hnb hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hw,hb.eventually self_mem_nhdsWithin] with n hn hpos
  change 0 < b n at hpos
  obtain ⟨bad,hm,hprob,he⟩ := hn
  refine ⟨bad,hm,hprob,?_⟩
  intro X hx R T hT x hxs y hys hxy
  have hd : Differentiable ℝ (deriv (kernelPilot (b n) X)) := by
    rw [kernelPilot_deriv hpos]
    exact fun t => ((pilot_fast hpos X).deriv_slope t).differentiableAt
  have h := (convex_Icc s (1-s)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hd t) (he X hx) hys hxs
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  rw [mul_comm,← le_div_iff₀ hT] at hxy
  exact h.trans ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq (by ring))

end OracleCount.KernelSlope
