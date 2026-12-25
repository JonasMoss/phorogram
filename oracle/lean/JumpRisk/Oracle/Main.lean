module

public import JumpRisk.Oracle.Upper
public import JumpRisk.Oracle.Lower

/-! # The oracle's loss for densities of bounded variation

`oracleLimit`: the oracle risk times n^{2/3} converges to the constant times the integral of
(f|f'|)^{2/3}, with the derivative of the absolutely continuous part. Jumps and singular parts do
not contribute. The density is extended from [0,1] by its end values, and then both bounds apply. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule

variable {f : ℝ → ℝ}

theorem ext_near {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ext f =ᶠ[𝓝 x] f := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact ext_eq (Ioo_subset_Icc_self hy)

theorem ae_Ioo : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))] with x hx h1
  exact ⟨hx.1, hx.2.lt_of_ne h1⟩

/-- A density of bounded variation, extended to the line. -/
theorem BVDensity.vdens (h : BVDensity f) : ∃ (M : ℝ) (v : ℝ → ℝ), VDens (ext f) M v := by
  obtain ⟨M, -, hM⟩ := h.bounded
  obtain ⟨p, q, hp, hq, e⟩ := h.bv.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hb : BoundedVariationOn f (uIcc 0 1) := by rw [uIcc_of_le zero_le_one]; exact h.bv
  have hm {u : ℝ → ℝ} (hu : MonotoneOn u (Icc 0 1)) : Measurable (ext u) :=
    Monotone.measurable fun x y hxy => hu (clip_mem x) (clip_mem y)
      (max_le_max le_rfl (min_le_min hxy le_rfl))
  have hf (x : ℝ) : f x = p x - q x := by rw [e]; rfl
  refine ⟨M, fun x => p x + q x, ⟨⟨?_, fun x => h.nonneg _ (clip_mem x),
    fun x => (le_abs_self _).trans (hM _ (clip_mem x)), ?_⟩, ?_, ?_, hp.add hq, ?_⟩⟩
  · rw [show ext f = ext p - ext q from funext fun x => hf _]
    exact (hm hp).sub (hm hq)
  · refine Eq.trans (intervalIntegral.integral_congr fun x hx => ?_) h.mass
    rw [uIcc_of_le zero_le_one] at hx
    exact ext_eq hx
  · filter_upwards [ae_Ioo, ae_restrict_of_ae hb.ae_differentiableAt_of_mem_uIcc] with x hx hd
    have h1 := hd (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx)
    exact ((ext_near hx).differentiableAt_iff.mpr h1).hasDerivAt
  · refine Integrable.congr (f := deriv f) hb.intervalIntegrable_deriv.1 ?_
    filter_upwards [ae_Ioo] with x hx
    exact (ext_near hx).deriv_eq.symm
  · intro x hx y hy hxy
    rw [ext_eq hx, ext_eq hy, hf, hf]
    have h1 := hp hx hy hxy
    have h2 := hq hx hy hxy
    rw [abs_le]
    constructor <;> linarith

/-- The extension does not change the constant. -/
theorem rate_ext (f : ℝ → ℝ) : sharpC * ∫ x, rate (ext f) x ∂unitVol = limitRisk f := by
  rw [limitRisk, intervalIntegral.integral_of_le zero_le_one]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_Ioo] with x hx
  rw [rate, (ext_near hx).deriv_eq, (ext_near hx).eq_of_nhds]

/-- **The oracle's loss for densities of bounded variation.** -/
theorem oracleLimit : OracleLimit := by
  intro f h
  obtain ⟨M, v, hv⟩ := h.vdens
  have hl : densLaw (ext f) = densLaw f := densLaw_congr fun _ hx => ext_eq hx
  have hi (n : ℕ) (_ : 1 ≤ n) : Integrable (oracleLoss (ext f)) (iidLaw (densLaw (ext f)) n) := by
    rw [hl, funext (oracleLoss_ext (n := n) f)]
    exact h.integrable_oracleLoss n
  have hr (n : ℕ) : ∫ X, oracleLoss (ext f) X ∂iidLaw (densLaw (ext f)) n =
      ∫ X, oracleLoss f X ∂sampleLaw f n := by
    rw [hl]; simp_rw [oracleLoss_ext]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hv.upper hi (half_pos hε), hv.lower hi (half_pos hε)] with n h1 h2
  rw [hr, rate_ext] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OracleCount.JumpRisk
