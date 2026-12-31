import StringBins.Rate
import Mathlib.Tactic

/-! # The rate of the vertices

`vertex_rate`: for small h the majorant of w(t) - t² has a vertex in (0,h) with probability at least
(2·4^(1/3) G - η) h, where G is the constant of the taut string. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare TautString
open OracleCount.Penalised.Local (Path)

variable {a b c h t x y s K δ η : ℝ} {w : Path}

/-- Near a point that is not a vertex the slope is constant. -/
theorem slope_near (hw : StringShare.Tame w) (h0 : ¬ Touch w 0) :
    ∃ r > 0, ∀ y, |y| < r → StringShare.slope w y = StringShare.slope w 0 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (same_near hw h0)
  refine ⟨r, hr, fun y hy => ?_⟩
  obtain ⟨e1, e2⟩ := h (by simpa [Real.dist_eq] using hy)
  unfold StringShare.slope; rw [e1, e2]

theorem fall_zero (hw : StringShare.Tame w) (h0 : ¬ Touch w 0) : ∀ᶠ h in 𝓝[>] (0:ℝ), fall h w = 0 := by
  obtain ⟨r, hr, h1⟩ := slope_near hw h0
  filter_upwards [Ioo_mem_nhdsGT hr] with h hh
  unfold fall; rw [h1 (-h) (by rw [abs_neg, abs_of_pos hh.1]; exact hh.2), sub_self]

theorem small_unit : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh using ⟨hh.1, hh.2.le⟩

/-- The part from the fall vanishes. -/
theorem fall_term : Tendsto (fun h => ∫ w, fall h w*|StringShare.slope w 0| ∂motion) (𝓝[>] 0) (𝓝 0) := by
  have hi : Integrable (fun w => fall 1 w*|StringShare.slope w 0|) motion :=
    ((fall_L3 1).mono_exponent (show (2:ℝ≥0∞) ≤ 3 by norm_num)).integrable_mul slope_L2.abs
  have e : ∫ _w : Path, (0:ℝ) ∂motion = 0 := integral_zero _ _
  refine Eq.subst (motive := fun r => Tendsto (fun h => ∫ w, fall h w*|StringShare.slope w 0| ∂motion)
    (𝓝[>] 0) (𝓝 r)) e ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun w => fall 1 w*|StringShare.slope w 0|)
    (.of_forall fun h => ((fall_meas h).mul
      (continuous_abs.measurable.comp_aemeasurable slope_meas)).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [small_unit] with h hh
    filter_upwards [fall_nonneg hh.1.le, fall_le hh.2] with w a b
    rw [Real.norm_of_nonneg (mul_nonneg a (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
  · filter_upwards [motion_tame, zero_free] with w a b
    refine tendsto_const_nhds.congr' ((fall_zero a b).mono fun h hh => ?_)
    beta_reduce; rw [hh, zero_mul]

theorem inv_large (c : ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), c ≤ 1/h - 2*h := by
  have h1 : Tendsto (fun h : ℝ => h⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [h1.eventually_ge_atTop (c+2), small_unit] with h a b
  rw [one_div]; linarith [b.2]

/-- The part from the height. -/
theorem calm_term : Tendsto (fun h => ∫ w, hull w 0 * calm h (1/h) w ∂motion) (𝓝[>] 0)
    (𝓝 (∫ w, hull w 0 ∂motion)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun w => |hull w 0|)
    (.of_forall fun h => (hull_meas.mul (calm_meas h _)).aestronglyMeasurable) ?_ height_int.abs ?_
  · refine .of_forall fun h => ae_of_all _ fun w => ?_
    have := calm_mem h (1/h) w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this.1]
    exact mul_le_of_le_one_right (abs_nonneg _) this.2
  · filter_upwards [motion_tame, zero_free] with w a b
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [fall_zero a b, inv_large |StringShare.slope w 0|] with h h1 h2
    rw [show calm h (1/h) w = 1 from ite_eq_left ⟨h1, h2⟩, mul_one]

/-- The mean slope on [0,h]. -/
theorem area_bound (hw : StringShare.Tame w) (ht : ∀ᵐ x, ¬ Touch w x) (h0 : ¬ Touch w 0)
    (h1 : ¬ Touch w 1) (hh : 0 < h) (hh1 : h ≤ 1) :
    |(∫ x in (0:ℝ)..h, StringShare.slope w x)/h| ≤ |StringShare.slope w 0| + |StringShare.slope w 1| := by
  have key : ‖∫ x in (0:ℝ)..h, StringShare.slope w x‖ ≤
      (|StringShare.slope w 0| + |StringShare.slope w 1|)*|h-0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [ht] with x hx hxm
    rw [uIoc_of_le hh.le] at hxm
    have a := slope_anti hw h0 hx hxm.1.le
    have b := slope_anti hw hx h1 (hxm.2.trans hh1)
    rw [Real.norm_eq_abs]
    have c1 := le_abs_self (StringShare.slope w 0)
    have c2 := neg_abs_le (StringShare.slope w 1)
    have c3 := abs_nonneg (StringShare.slope w 0)
    have c4 := abs_nonneg (StringShare.slope w 1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  rwa [sub_zero, abs_of_pos hh] at key

/-- The part from the slopes. -/
theorem area_term : Tendsto (fun h => ∫ w, clip (1/h) (StringShare.slope w 0) *
    ((∫ x in (0:ℝ)..h, StringShare.slope w x)/h) ∂motion) (𝓝[>] 0)
    (𝓝 (∫ w, StringShare.slope w 0^2 ∂motion)) := by
  have hi : Integrable (fun w => |StringShare.slope w 0| *
      (|StringShare.slope w 0| + |StringShare.slope w 1|)) motion :=
    slope_L2.abs.integrable_mul (slope_L2.abs.add
      ((slope_at 1).1.mono_exponent (show (2:ℝ≥0∞) ≤ 3 by norm_num)).abs)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [small_unit] with h hh
    exact (((clip_meas _).comp_aemeasurable slope_meas).mul
      ((area_int hh.1.le).aestronglyMeasurable.aemeasurable.div_const _)).aestronglyMeasurable
  · filter_upwards [small_unit] with h hh
    filter_upwards [motion_tame, not_touch, zero_free, free_at 1] with w a b c d
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (clip_le (by have := hh.1; positivity) _).1 (area_bound a b c d hh.1 hh.2) (abs_nonneg _)
      (abs_nonneg _)
  · filter_upwards [motion_tame, zero_free] with w a b
    obtain ⟨r, hr, h1⟩ := slope_near a b
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr, inv_large |StringShare.slope w 0|, small_unit] with h h2 h3 h4
    have e : ∫ x in (0:ℝ)..h, StringShare.slope w x = h*StringShare.slope w 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => StringShare.slope w 0) fun x hx => ?_]
      · simp
      · rw [uIcc_of_le h2.1.le] at hx
        exact h1 x (by rw [abs_of_nonneg hx.1]; exact hx.2.trans_lt h2.2)
    rw [e, clip_eq (by linarith [h4.1]), mul_div_cancel_left₀ _ h4.1.ne']; ring

/-- The lower bound for the rate at h. -/
def rate (δ h : ℝ) : ℝ :=
  ∫ w, clip (1/h) (StringShare.slope w 0) * ((∫ x in (0:ℝ)..h, StringShare.slope w x)/h) ∂motion +
    2*∫ w, hull w 0 * calm h (1/h) w ∂motion -
    (2*δ + √h/δ^2*(∫ w, fall 1 w^2 ∂motion + ∫ w, move w^6 ∂motion) +
      ∫ w, fall h w*|StringShare.slope w 0| ∂motion) - h*∫ w, |StringShare.slope w 0| ∂motion

theorem rate_le (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) :
    rate δ h * h ≤ motion.real {w | rgt w 0 < h} := by
  have hK : 0 ≤ 1/h := by positivity
  have h2 := (slope_inc_le hh (clip_meas (1/h)) (fun s => (clip_le hK s).1)
    fun s t hst => clip_sub _ hst).trans (ratio_le hh)
  rw [clip_identity hh.le hK] at h2
  obtain ⟨i1, e1⟩ := loss_int hh δ
  have i2 : Integrable (fun w => hull w 0 * calm h (1/h) w) motion :=
    height_int.mono (hull_meas.mul (calm_meas h _)).aestronglyMeasurable (ae_of_all _ fun w => by
      have := calm_mem h (1/h) w
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this.1]
      exact mul_le_of_le_one_right (abs_nonneg _) this.2)
  have i3 : Integrable (fun w => hull w 0 * (clip (1/h) (StringShare.slope w 0) -
      clip (1/h) (StringShare.slope w (-h) - 2*h))) motion := by
    have mh : AEMeasurable (fun w => StringShare.slope w (-h) - 2*h) motion :=
      (slope_at (-h)).1.aestronglyMeasurable.aemeasurable.sub_const _
    refine ((clip_mul hK slope_meas height_int).sub (clip_mul hK mh height_int)).congr
      (ae_of_all _ fun w => ?_)
    simp only [Pi.sub_apply]; ring
  have h3 := integral_mono_ae ((i2.const_mul (2*h)).sub i1) i3 (height_term (K := 1/h) hh h1 hδ)
  simp only [Pi.sub_apply] at h3
  rw [integral_sub (i2.const_mul (2*h)) i1, integral_const_mul, e1] at h3
  have h4 : -(∫ w, |StringShare.slope w 0| ∂motion) ≤
      ∫ w, clip (1/h) (StringShare.slope w 0) ∂motion := by
    rw [← integral_neg]
    refine integral_mono (slope_L2.integrable one_le_two).abs.neg
      ((clip_int hK slope_meas).integrable le_top) fun w => ?_
    exact (abs_le.1 (clip_le hK (StringShare.slope w 0)).1).1
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg h)
  have e2 : (∫ w, clip (1/h) (StringShare.slope w 0) *
      ((∫ x in (0:ℝ)..h, StringShare.slope w x)/h) ∂motion)*h =
      ∫ w, clip (1/h) (StringShare.slope w 0) * (∫ x in (0:ℝ)..h, StringShare.slope w x) ∂motion := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun w => by field_simp)
  have e3 : √h^3 = √h*h := by rw [pow_succ, Real.sq_sqrt hh.le, mul_comm]
  rw [e3] at h3
  unfold rate
  have e4 : √h/δ^2*(∫ w, fall 1 w^2 ∂motion + ∫ w, move w^6 ∂motion)*h =
    √h*h/δ^2*(∫ w, fall 1 w^2 ∂motion + ∫ w, move w^6 ∂motion) := by ring
  rw [sub_mul, sub_mul, add_mul, add_mul, add_mul, e2, e4]
  linarith

theorem rate_tendsto (δ : ℝ) : Tendsto (rate δ) (𝓝[>] 0) (𝓝 (2*(4^(1/3:ℝ)*tautG) - 2*δ)) := by
  have h1 : 4^(1/3:ℝ)*tautG = 4 * ∫ w, top w^2 ∂motion := by
    rw [top_const.2, ← mul_assoc, ← Real.rpow_add four_pos]; norm_num
  have e : 2*(4^(1/3:ℝ)*tautG) - 2*δ = ∫ w, StringShare.slope w 0^2 ∂motion +
      2*∫ w, hull w 0 ∂motion - (2*δ + √0/δ^2*(∫ w, fall 1 w^2 ∂motion + ∫ w, move w^6 ∂motion) + 0) -
      0*∫ w, |StringShare.slope w 0| ∂motion := by
    rw [h1, slope_sq, height_eq, Real.sqrt_zero]; ring
  rw [e]
  have h2 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun h : ℝ => √h) (𝓝[>] 0) (𝓝 √0) := (Real.continuous_sqrt.tendsto 0).comp h2
  exact ((area_term.add (calm_term.const_mul 2)).sub ((tendsto_const_nhds.add
    ((h3.div_const _).mul_const _)).add fall_term)).sub (h2.mul_const _)

/-- **The rate of the vertices.** For small h the majorant of w(t) - t² has a vertex in (0,h) with
probability at least (2·4^(1/3) G - η) h. -/
theorem vertex_rate (hη : 0 < η) : ∀ᶠ h in 𝓝[>] (0:ℝ),
    (2*(4^(1/3:ℝ)*tautG) - η)*h ≤ motion.real {w | rgt w 0 < h} := by
  have h1 := (rate_tendsto (η/4)).eventually_const_lt
    (show 2*(4^(1/3:ℝ)*tautG) - η < 2*(4^(1/3:ℝ)*tautG) - 2*(η/4) by linarith)
  filter_upwards [h1, small_unit] with h h2 h3
  exact (mul_le_mul_of_nonneg_right h2.le h3.1.le).trans (rate_le h3.1 h3.2 (by positivity))

end OracleCount.StringBins
