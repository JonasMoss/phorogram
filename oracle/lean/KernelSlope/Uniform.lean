module
public import KernelSlope.UniformDensity
public import KernelSlope.UniformMean
public import KernelSlope.UniformNoise
import Mathlib.Tactic

/-! # Uniform slope consistency of the reflected Gaussian pilot

For oracle/notes/ratio-one-general.md, §1. The derivative is bounded
on the entire unit interval and consistent on every fixed interior
strip. The two bounds hold outside the same measurable event.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ}

theorem kernel_uniform_slope (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {s ε : ℝ}, 0 < s → 0 < ε →
      ∀ᶠ n in atTop, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
        (iidLaw (densLaw f) n).real bad ≤ 4/(n:ℝ) ∧ ∀ X ∉ bad,
          (∀ x ∈ Icc (0:ℝ) 1, |deriv (kernelPilot (b n) X) x| ≤ M) ∧
          ∀ x ∈ Icc s (1-s), |deriv (kernelPilot (b n) X) x - deriv f x| ≤ ε := by
  have h := smooth_h1_density hf hp
  obtain ⟨D,hD,hd,hm⟩ := uniform_mean h hf
  refine ⟨D+1,by positivity,?_⟩
  intro s ε hs he
  filter_upwards [hb.eventually self_mem_nhdsWithin,
    (hb.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one),
    hb.eventually (hm (half_pos hs) (half_pos he)),
    uniform_noise h hb hnb (lt_min zero_lt_one (half_pos he))] with n hpos hlt hmean hn
  change 0 < b n at hpos
  change b n < 1 at hlt
  obtain ⟨bad,hme,hprob,hw⟩ := hn
  refine ⟨bad,hme,hprob,?_⟩
  intro X hx
  constructor
  · intro x ht
    have hnoise := (hw X hx x ht).trans (min_le_left _ _)
    linarith only [hnoise,hd (b n) hpos hlt.le x ht,
      abs_sub_abs_le_abs_sub (deriv (kernelPilot (b n) X) x) (slopeSum (meanCoef f (b n)) x)]
  · rintro x ⟨hl,hr⟩
    have hnoise := (hw X hx x ⟨by linarith,by linarith⟩).trans (min_le_right _ _)
    have hbias := hmean x ⟨by linarith,by linarith⟩
    exact (abs_sub_le _ _ _).trans ((add_le_add hnoise hbias).trans_eq (add_halves ε))

/-- For a fixed accuracy, the probability that some point of the
strip exceeds that error tends to zero. -/
theorem kernel_interior_prob (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop)
    {s ε : ℝ} (hs : 0 < s) (he : 0 < ε) :
    Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real
      {X | ∃ x ∈ Icc s (1-s), ε < |deriv (kernelPilot (b n) X) x - deriv f x|}) atTop (𝓝 0) := by
  obtain ⟨_,_,hw⟩ := kernel_uniform_slope hf hp hb hnb
  refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_
    (show Tendsto (fun n : ℕ => 4/(n:ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [hw hs he] with n hn
  obtain ⟨bad,_,hm,hgood⟩ := hn
  refine (measureReal_mono ?_).trans hm
  rintro X ⟨x,hx,ht⟩
  exact by_contra fun h => ht.not_ge ((hgood X h).2 x hx)

end OracleCount.KernelSlope
