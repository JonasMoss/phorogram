module
public import KernelSlope.UniformMeanLocal
import Mathlib.Tactic

/-! # Uniform consistency of the mean slope in the interior

For oracle/notes/ratio-one-general.md, §1. Reflection forces the
mean slope to vanish at the endpoints. The first sine mode gives
normalization on every closed strip away from them.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {s ε b x : ℝ} {v : ℝ → ℝ}

theorem first_sine_lower (hs : 0 < s) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Ioo s (1-s), m ≤ sinB 1 x := by
  by_cases h : s ≤ 1-s
  · obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h)
      (sinB_cont 1).continuousOn
    have h0 := hs.trans_le ht.1
    have h1 : t < 1 := by linarith [ht.2]
    refine ⟨sinB 1 t,?_,fun x hx => hmin (Ioo_subset_Icc_self hx)⟩
    rw [sinB,Nat.cast_one,mul_one]
    refine mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    exact mul_lt_of_lt_one_right Real.pi_pos h1
  · exact ⟨1,one_pos,fun _ hx => (h (hx.1.trans hx.2).le).elim⟩

theorem sineKernel_error (hv : ContinuousOn v (Icc 0 1)) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1,
      |(∫ t in (0:ℝ)..1, sineKernel b x t * v t) -
        (∫ t in (0:ℝ)..1, sineKernel b x t) * v x| ≤ ε := by
  filter_upwards [self_mem_nhdsWithin,sineKernel_local hv he] with b hb h x hx
  have hk := sineKernel_cont (show 0 < b from hb) x
  have hi : IntervalIntegrable (fun t => sineKernel b x t * v t) volume 0 1 :=
    (hk.continuousOn.mul hv).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub hi
    ((hk.intervalIntegrable _ _).mul_const _)]
  simpa only [mul_sub] using h x hx

theorem sineKernel_interior_mass (hs : 0 < s) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ Ioo s (1-s),
      |(∫ t in (0:ℝ)..1, sineKernel b x t) - 1| ≤ ε := by
  obtain ⟨m,hm,hmin⟩ := first_sine_lower hs
  have hw : Tendsto (fun b => weight b 1) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hc : Continuous fun b => weight b 1 := by unfold weight; fun_prop
    simpa [ContinuousWithinAt,weight] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hw (ε/2) (half_pos he),
    sineKernel_error (sinB_cont 1).continuousOn (show 0 < ε/2*m by positivity)]
    with b hb hb' h x hx
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ha := h x hx'
  rw [sineKernel_first (show 0 < b from hb),← sub_mul,abs_mul,
    abs_of_pos (hm.trans_le (hmin x hx)),abs_sub_comm] at ha
  rw [Real.dist_eq] at hb'
  have hdiff := (mul_le_mul_iff_left₀ (hm.trans_le (hmin x hx))).mp
    (ha.trans (mul_le_mul_of_nonneg_left (hmin x hx) (half_pos he).le))
  exact (abs_sub_le _ (weight b 1) _).trans ((add_le_add hdiff hb'.le).trans_eq (add_halves ε))

theorem sineKernel_interior (hv : ContinuousOn v (Icc 0 1)) (hs : 0 < s) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ Ioo s (1-s),
      |(∫ t in (0:ℝ)..1, sineKernel b x t * v t) - v x| ≤ ε := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hM : 0 < max D 1 := by positivity
  filter_upwards [sineKernel_error hv (half_pos he),sineKernel_interior_mass hs
    (show 0 < ε/2 / max D 1 by positivity)] with b h h' x hx
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hvx : |v x| ≤ max D 1 := by
    rw [← Real.norm_eq_abs]
    exact (hD x hx').trans (le_max_left _ _)
  refine (abs_sub_le _ ((∫ t in (0:ℝ)..1, sineKernel b x t) * v x) _).trans
    ((add_le_add (h x hx') ?_).trans_eq (add_halves ε))
  rw [← sub_one_mul,abs_mul]
  exact (mul_le_mul (h' x hx) hvx (abs_nonneg _) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hM.ne')

/-- The mean slope stays bounded on the entire support, and converges
uniformly to the density slope on each fixed interior strip. -/
theorem uniform_mean {f : ℝ → ℝ} (h : H1Density f) (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x ∈ Icc (0:ℝ) 1, |slopeSum (meanCoef f b) x| ≤ D) ∧
      ∀ {s ε : ℝ}, 0 < s → 0 < ε → ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ Ioo s (1-s),
        |slopeSum (meanCoef f b) x - deriv f x| ≤ ε := by
  have hv := hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  refine ⟨max D 0,le_max_right _ _,?_,?_⟩
  · intro b hb _ x _
    rw [mean_slope_integral h hb]
    refine sineKernel_contraction hb x hv ?_
    intro t ht
    rw [← Real.norm_eq_abs]
    exact (hD t ht).trans (le_max_left _ _)
  · intro s ε hs he
    filter_upwards [self_mem_nhdsWithin,sineKernel_interior hv hs he] with b hb hu x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [mean_slope_integral h (show 0 < b from hb)]
    simpa only [derivWithin_of_mem_nhds (Icc_mem_nhds hx'.1 hx'.2)] using hu x hx

end OracleCount.KernelSlope
