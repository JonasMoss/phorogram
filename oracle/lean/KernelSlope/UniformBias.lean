module
public import KernelSlope.UniformBiasKernel
import Mathlib.Tactic

/-! # Uniform linear bias bound for the mean slope

For oracle/notes/ratio-one-general.md, §1. Applying the first
moment bound to the first sine mode controls the mass defect
uniformly on an interior strip. Applying it to the density slope
then bounds the bias by a constant times the bandwidth.
-/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

theorem sineKernel_mass_rate {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, 0 < b → b ≤ 1 → ∀ x ∈ Icc s (1-s),
      |(∫ t in (0:ℝ)..1, sineKernel b x t) - 1| ≤ C*b := by
  obtain ⟨m,hm,hmin⟩ := first_sine_lower (half_pos hs)
  refine ⟨48*(√2 * Real.pi)/m + Real.pi^2/2,by positivity,?_⟩
  intro b hb hb1 x hx
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hmx := hmin x ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ha := sineKernel_lip_error hb hb1 hx' (sinB_cont 1).continuousOn
    (by positivity : 0 ≤ √2 * Real.pi) (fun t _ => first_sine_lip t x)
  rw [sineKernel_first hb,← sub_mul,abs_mul,abs_of_pos (hm.trans_le hmx),abs_sub_comm] at ha
  rw [add_mul]
  refine (abs_sub_le _ (weight b 1) _).trans (add_le_add ?_ (weight_first_rate hb hb1))
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  exact (mul_le_mul_of_nonneg_left hmx (abs_nonneg _)).trans ha

/-- For Lipschitz density slopes the mean pilot slope has bias O(b),
uniformly over any closed interior strip. -/
theorem uniform_bias {f : ℝ → ℝ} (h : H1Density f) (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    {L : ℝ≥0} (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    {s : ℝ} (hs : 0 < s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℝ}, 0 < b → b ≤ 1 → ∀ x ∈ Icc s (1-s),
      |slopeSum (meanCoef f b) x - deriv f x| ≤ A*b := by
  have hv := hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨C,hC,hm⟩ := sineKernel_mass_rate hs
  refine ⟨48*L + C*max D 0,by positivity,?_⟩
  intro b hb hb1 x hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hx'' := Ioo_subset_Icc_self hx'
  have hvx : |derivWithin f (Icc 0 1) x| ≤ max D 0 := by
    rw [← Real.norm_eq_abs]
    exact (hD x hx'').trans (le_max_left _ _)
  have ha := sineKernel_lip_error hb hb1 hx'' hv L.coe_nonneg (by
    intro t ht
    simpa only [Real.dist_eq,abs_sub_comm t x] using hl.dist_le_mul t ht x hx'')
  rw [mean_slope_integral h hb,← derivWithin_of_mem_nhds (Icc_mem_nhds hx'.1 hx'.2),add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add ha ?_)
  rw [← sub_one_mul,abs_mul]
  exact (mul_le_mul (hm hb hb1 x hx) hvx (abs_nonneg _) (by positivity)).trans_eq (by ring)

end OracleCount.KernelSlope
