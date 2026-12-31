import StringShare.Share

/-! # The shares: a third and two thirds

The mean height of the majorant above the path is three times the mean of |a|b, by scaling
(`height_scale`). It is also twice the mean of Z², because the highest value minus the majorant at 0 is
the integral of the slope (`height_eq`). `bias_third` follows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringShare
open OracleCount.TautString TautRange GrownNoise
open OracleCount.Penalised.Local (Path)

variable {w : Path} {a b c x z q : ℝ}

theorem height_int : Integrable (hull · 0) motion := by
  refine (top_value.1).mono' hull_meas.aestronglyMeasurable ?_
  filter_upwards [motion_tame, motion_zero, top_spec] with w h1 h2 h3
  have h4 := hull_ge h1 0
  have h5 := hull_le (m := V w (top w)) (c := 0) h1 (fun s => by rw [zero_mul, add_zero]; exact h3.1 s) 0
  have h6 : V w 0 = 0 := by simp [V, h2]
  rw [Real.norm_eq_abs, abs_of_nonneg (h6.symm.trans_le h4)]
  linarith

/-- The majorant in another scale. -/
theorem scale_le (hq : 0 < q) (h1 : Tame w) (h2 : ¬ Touch w 0) (h3 : Tame (stretch (q^2) w)) :
    hull w 0 ≤ q*hull (stretch (q^2) w) 0 + (1/q^3 - 1)*(-lft w 0*rgt w 0) := by
  obtain ⟨c, hc⟩ := exists_line h3 0
  obtain ⟨a1, a2, a3, a4, -⟩ := line_above h1 h2
  have key (u : ℝ) : V w u ≤ q*hull (stretch (q^2) w) 0 + c/q*u + (1/q^3-1)*u^2 := by
    have h4 := hc (u/q^2)
    have h5 : V (stretch (q^2) w) (u/q^2) = (√(q^2))⁻¹ * w (q^2*(u/q^2)) - (u/q^2)^2 := rfl
    rw [h5, Real.sqrt_sq hq.le, mul_div_cancel₀ _ (by positivity), sub_zero] at h4
    have h6 := mul_le_mul_of_nonneg_left h4 hq.le
    have e1 : q*(q⁻¹*w u - (u/q^2)^2) = w u - 1/q^3*u^2 := by field_simp
    have e2 : q*(hull (stretch (q^2) w) 0 + c*(u/q^2)) = q*hull (stretch (q^2) w) 0 + c/q*u := by
      field_simp
    rw [e1, e2] at h6
    unfold V; linarith
  have ha := key (lft w 0)
  have hb := key (rgt w 0)
  have hd : 0 < rgt w 0 - lft w 0 := by linarith
  have e : (rgt w 0 - lft w 0)*hull w 0 = rgt w 0*V w (lft w 0) + (-lft w 0)*V w (rgt w 0) := by
    have h5 := a3 (rgt w 0)
    have h6 := a4 (lft w 0)
    have h7 : V w (rgt w 0) = V w (lft w 0) + slope w 0*(rgt w 0 - lft w 0) := by linarith
    rw [h7]; unfold hull; ring
  refine le_of_mul_le_mul_left ?_ hd
  rw [e]
  have h8 := mul_le_mul_of_nonneg_left ha a2.le
  have h9 := mul_le_mul_of_nonneg_left hb (neg_nonneg.2 a1.le)
  linarith

/-- **The mean height is three times the mean of |a|b.** -/
theorem height_scale : ∫ w, hull w 0 ∂motion = 3 * ∫ w, -lft w 0 * rgt w 0 ∂motion := by
  let H := ∫ w, hull w 0 ∂motion
  let A := ∫ w, -lft w 0 * rgt w 0 ∂motion
  have hA := ab_int.2.2.2
  have key {q : ℝ} (hq : 0 < q) : H*(1-q) ≤ (1/q^3-1)*A := by
    have hs := stretch_law (show 0 < q^2 by positivity)
    have i1 : Integrable (fun w => hull (stretch (q^2) w) 0) motion :=
      hs.integrable_comp_of_integrable height_int
    have e1 : ∫ w, hull (stretch (q^2) w) 0 ∂motion = H := by
      have h3 : AEStronglyMeasurable (hull · 0) (motion.map (stretch (q^2))) :=
        hs.map_eq.symm ▸ hull_meas.aestronglyMeasurable
      rw [← integral_map (stretch_meas _).aemeasurable h3, hs.map_eq]
    have h1 : H ≤ ∫ w, (q*hull (stretch (q^2) w) 0 + (1/q^3 - 1)*(-lft w 0*rgt w 0)) ∂motion := by
      refine integral_mono_ae height_int ((i1.const_mul q).add (hA.const_mul _)) ?_
      filter_upwards [motion_tame, zero_free, hs.quasiMeasurePreserving.ae motion_tame] with w h1 h2 h3
      exact scale_le hq h1 h2 h3
    rw [integral_add (i1.const_mul q) (hA.const_mul _), integral_const_mul, integral_const_mul, e1] at h1
    change H ≤ q*H + (1/q^3-1)*A at h1
    linarith
  have e {q : ℝ} (hq : 0 < q) : (1/q^3-1)*A = A*((1+q+q^2)/q^3)*(1-q) := by field_simp; ring
  have hc : Tendsto (fun q : ℝ => A*((1+q+q^2)/q^3)) (𝓝 1) (𝓝 (3*A)) := by
    have h1 : Continuous fun q : ℝ => 1+q+q^2 := by fun_prop
    have h2 : Continuous fun q : ℝ => q^3 := by fun_prop
    have : ContinuousAt (fun q : ℝ => A*((1+q+q^2)/q^3)) 1 :=
      (h1.continuousAt.div h2.continuousAt (by norm_num)).const_mul A
    convert this.tendsto using 2; norm_num; ring
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    have := key hq.1
    rw [e hq.1] at this
    exact le_of_mul_le_mul_right this (by linarith [hq.2])
  · refine le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq : 1 < q := hq
    have := key (zero_lt_one.trans hq)
    rw [e (zero_lt_one.trans hq)] at this
    have h1 : 0 < q-1 := by linarith
    refine le_of_mul_le_mul_right ?_ h1
    change _ ≤ H*(q-1)
    linarith

/-- The integral of a function that is positive before z and negative after it. -/
theorem signed {g : ℝ → ℝ} (z : ℝ) (hi : IntervalIntegrable g volume 0 z)
    (h : ∀ᵐ x, (x < z → 0 ≤ g x) ∧ (z < x → g x ≤ 0)) :
    ∫⁻ x, ENNReal.ofReal (if 0 < x then g x else -g x) = ENNReal.ofReal (∫ x in 0..z, g x) := by
  have hz : ∀ᵐ x : ℝ, x ≠ z := by simp [ae_iff]
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  rcases le_total 0 z with hz0 | hz0
  · rw [intervalIntegral.integral_of_le hz0, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz0).1 hi)
      ((ae_restrict_iff' measurableSet_Ioc).2 (by
        filter_upwards [h, hz] with x h1 h2 h3 using h1.1 (lt_of_le_of_ne h3.2 h2))),
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_
    filter_upwards [h, hz, h0] with x h1 h2 h3
    by_cases hx : 0 < x
    · by_cases hx' : x ≤ z
      · rw [indicator_of_mem (show x ∈ Ioc 0 z from ⟨hx, hx'⟩), ite_eq_left hx]
      · rw [indicator_of_notMem (show x ∉ Ioc 0 z from fun h => hx' h.2), ite_eq_left hx]
        exact ENNReal.ofReal_of_nonpos (h1.2 (not_le.1 hx'))
    · rw [indicator_of_notMem (show x ∉ Ioc 0 z from fun h => hx h.1), ite_eq_right hx]
      refine ENNReal.ofReal_of_nonpos (neg_nonpos.2 (h1.1 ?_))
      exact (lt_of_le_of_ne (not_lt.1 hx) h3).trans_le hz0
  · have hi' : IntegrableOn (fun x => -g x) (Ioc z 0) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz0).1 hi.symm).neg
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le hz0, ofReal_integral_eq_lintegral_ofReal
      hi'
      ((ae_restrict_iff' measurableSet_Ioc).2 (by
        filter_upwards [h] with x h1 h3 using neg_nonneg.2 (h1.2 h3.1))),
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_
    filter_upwards [h, hz, h0] with x h1 h2 h3
    by_cases hx : 0 < x
    · rw [indicator_of_notMem (show x ∉ Ioc z 0 from fun h => absurd h.2 (not_le.2 hx)), ite_eq_left hx]
      exact ENNReal.ofReal_of_nonpos (h1.2 (hz0.trans_lt hx))
    · by_cases hx' : z < x
      · rw [indicator_of_mem (show x ∈ Ioc z 0 from ⟨hx', not_lt.1 hx⟩), ite_eq_right hx]
      · rw [indicator_of_notMem (show x ∉ Ioc z 0 from fun h => hx' h.1), ite_eq_right hx]
        exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (h1.1 (lt_of_le_of_ne (not_lt.1 hx') h2)))

/-- The highest value minus the majorant at 0. -/
theorem drop_eq (h1 : Tame w) (h2 : ∀ᵐ x, ¬ Touch w x) (h3 : ∀ t, V w t ≤ V w z) :
    ENNReal.ofReal (V w z - hull w 0) =
      ∫⁻ x, ENNReal.ofReal (if 0 < x then slope w x else -slope w x) := by
  have h4 : IsTop w 0 z := fun s => by simpa using h3 s
  have h5 : hull w z = V w z := (hull_touch ⟨0, h4⟩).2.2.1
  have h6 : IntervalIntegrable (slope w) volume 0 z ∧ ∫ x in 0..z, slope w x = hull w z - hull w 0 := by
    rcases le_total 0 z with h | h
    · exact hull_ftc h1 h2 h
    · obtain ⟨a1, a2⟩ := hull_ftc h1 h2 h
      refine ⟨a1.symm, ?_⟩
      rw [intervalIntegral.integral_symm, a2]; ring
  rw [signed z h6.1, h6.2, h5]
  filter_upwards [h2] with x hx
  obtain ⟨a1, a2, a3, a4, -⟩ := line_above h1 hx
  constructor
  · intro h
    by_contra hn
    linarith [top_mono a3 h4 (not_le.1 hn)]
  · intro h
    by_contra hn
    linarith [top_mono h4 a4 (not_le.1 hn)]

theorem square_eq (z : ℝ) : ENNReal.ofReal (z^2) =
    ∫⁻ x, ENNReal.ofReal (if 0 < x then 2*z-2*x else -(2*z-2*x)) := by
  rw [signed z ((by fun_prop : Continuous fun x : ℝ => 2*z-2*x).intervalIntegrable _ _)
    (ae_of_all _ fun x => ⟨fun h => by linarith, fun h => by linarith⟩)]
  congr 1
  rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]; ring

/-- **The mean height is twice the mean of Z².** -/
theorem height_eq : ∫ w, hull w 0 ∂motion = 2 * ∫ w, top w^2 ∂motion := by
  let φ (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (if 0 < x then y-2*x else -(y-2*x))
  have hφ : Measurable fun p : ℝ × ℝ => φ p.1 p.2 :=
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
      (by fun_prop)).ennreal_ofReal
  have e1 : ∫⁻ w, ENNReal.ofReal (V w (top w) - hull w 0) ∂motion =
      ∫⁻ w, (∫⁻ x : ℝ, φ x (slope (see x w) 0)) ∂motion := by
    refine lintegral_congr_ae ?_
    filter_upwards [motion_tame, not_touch, top_spec] with w h1 h2 h3
    rw [drop_eq h1 h2 h3.1]
    refine lintegral_congr_ae (h2.mono fun x hx => ?_)
    simp only [φ, see_slope h1 hx, add_sub_cancel_right]
  have e2 : ∫⁻ w, ENNReal.ofReal (top w^2) ∂motion = ∫⁻ w, (∫⁻ x : ℝ, φ x (2*top w)) ∂motion :=
    lintegral_congr fun w => square_eq (top w)
  have m1 : AEMeasurable (Function.uncurry fun x w => φ x (slope (see x w) 0)) (volume.prod motion) := by
    have h1 : AEMeasurable (fun p : ℝ × Path => slope p.2 0) (volume.prod motion) := slope_meas.comp_snd
    have h2 : AEMeasurable (fun p : ℝ × Path => φ p.1 (slope p.2 0)) (volume.prod motion) :=
      hφ.comp_aemeasurable (measurable_fst.aemeasurable.prodMk h1)
    exact h2.comp_quasiMeasurePreserving (see_prod volume).quasiMeasurePreserving
  have m2 : AEMeasurable (Function.uncurry fun (x : ℝ) w => φ x (2*top w)) (volume.prod motion) :=
    hφ.comp_aemeasurable (measurable_fst.aemeasurable.prodMk (top_law.1.comp_snd.const_mul 2))
  have e3 : ∫⁻ w, ENNReal.ofReal (V w (top w) - hull w 0) ∂motion =
      ∫⁻ w, ENNReal.ofReal (top w^2) ∂motion := by
    rw [e1, e2, ← lintegral_lintegral_swap m1, ← lintegral_lintegral_swap m2]
    refine lintegral_congr fun x => ?_
    have hx : Measurable (φ x) := hφ.comp measurable_prodMk_left
    have h1 : ∫⁻ w, φ x (slope (see x w) 0) ∂motion = ∫⁻ w, φ x (slope w 0) ∂motion := by
      have h3 : AEMeasurable (fun w => φ x (slope w 0)) (motion.map (see x)) :=
        (see_law x).map_eq.symm ▸ hx.comp_aemeasurable slope_meas
      rw [← lintegral_map' h3 (see_meas x).aemeasurable, (see_law x).map_eq]
    rw [h1, ← lintegral_map' hx.aemeasurable slope_meas, slope_law,
      lintegral_map' hx.aemeasurable (top_law.1.const_mul 2)]
  have h1 : ∀ᵐ w ∂motion, 0 ≤ V w (top w) - hull w 0 := by
    filter_upwards [motion_tame, top_spec] with w h1 h3
    have := hull_le (m := V w (top w)) (c := 0) h1
      (fun s => by rw [zero_mul, add_zero]; exact h3.1 s) 0
    linarith
  have h2 : ∫ w, (V w (top w) - hull w 0) ∂motion = ∫ w, top w^2 ∂motion := by
    rw [integral_eq_lintegral_of_nonneg_ae h1 (top_value.1.sub height_int).aestronglyMeasurable, e3,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => sq_nonneg _)
      (top_law.1.pow_const 2).aestronglyMeasurable]
  rw [integral_sub top_value.1 height_int, top_value.2] at h2
  linarith

/-- **A third of the string's loss is bias, two thirds are noise**, in the local model w(t) - t². Here
(a,b) is the bin of 0 and N the mean slope of the Brownian motion on it. The slope error N - (a+b) has
the mean square 4^(1/3) G, the bias -(a+b) has a third of it, the noise N has two thirds, and
the two are uncorrelated. -/
theorem bias_third :
    ∫ w, (noise w 0 - (lft w 0 + rgt w 0))^2 ∂motion = 4^(1/3:ℝ)*tautG ∧
    ∫ w, (lft w 0 + rgt w 0)^2 ∂motion = 4^(1/3:ℝ)*tautG/3 ∧
    ∫ w, noise w 0^2 ∂motion = 2*(4^(1/3:ℝ)*tautG)/3 ∧
    ∫ w, noise w 0*(lft w 0 + rgt w 0) ∂motion = 0 := by
  obtain ⟨i1, i2, i3, -⟩ := ab_int
  obtain ⟨c1, c2⟩ := cross_zero
  have h1 := height_scale
  have h2 := height_eq
  have h3 : 4^(1/3:ℝ)*tautG = 4 * ∫ w, top w^2 ∂motion := by
    rw [top_const.2, ← mul_assoc, ← Real.rpow_add four_pos]; norm_num
  have h4 : ∫ w, (noise w 0 - (lft w 0 + rgt w 0))^2 ∂motion = 4 * ∫ w, top w^2 ∂motion := by
    rw [← slope_sq]
    refine integral_congr_ae (noise_ae.mono fun w h => ?_)
    beta_reduce; rw [h]; ring
  have h5 : ∫ w, (noise w 0 - (lft w 0 + rgt w 0))^2 ∂motion =
      ∫ w, noise w 0^2 ∂motion - 2 * ∫ w, noise w 0*(lft w 0 + rgt w 0) ∂motion +
        ∫ w, (lft w 0 + rgt w 0)^2 ∂motion := by
    rw [← integral_const_mul, ← integral_sub i3 (i2.const_mul 2),
      ← integral_add (int_sub i3 (i2.const_mul 2)) i1]
    exact integral_congr_ae (ae_of_all _ fun w => by beta_reduce; ring)
  rw [h3]
  refine ⟨h4, by linarith, by linarith, c1⟩

end OracleCount.StringShare
