import StringShare.Bins
import BrownianRange.Smooth

/-! # The highest vertex, and the point 0 is not a vertex

`top w` is the point where w(t) - t² is largest. It has Chernoff's law, with a finite third moment
(`top_cube`), and the mean of the largest value is three times the mean of its square (`top_value`).
Almost surely 0 is not a vertex (`zero_free`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringShare
open OracleCount.TautString TautRange GrownNoise
open OracleCount.Penalised.Local (wiener wiener_brownian Path)

variable {w : Path} {x t u : ℝ}

theorem right_brownian : IsBrownianReal (fun (t : ℝ≥0) (w : Path) => w t) motion where
  toIsPreBrownianReal := by
    refine (motion_gauss.comp_right ((↑) : ℝ≥0 → ℝ)).isPreBrownianReal_of_covariance
      (fun t => motion_mean t) fun s t hst => ?_
    have hst' : (s:ℝ) ≤ t := hst
    refine (motion_cov s t).trans ?_
    rw [K, abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg, abs_of_nonpos (sub_nonpos.2 hst')]; ring
  cont := ae_of_all _ fun w => by fun_prop

theorem left_brownian : IsBrownianReal (fun (t : ℝ≥0) (w : Path) => w (-t)) motion where
  toIsPreBrownianReal := by
    refine (motion_gauss.comp_right (fun t : ℝ≥0 => -(t:ℝ))).isPreBrownianReal_of_covariance
      (fun t => motion_mean _) fun s t hst => ?_
    have hst' : (s:ℝ) ≤ t := hst
    refine (motion_cov (-s) (-t)).trans ?_
    rw [K, abs_neg, abs_neg, abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg, abs_of_nonneg (by linarith)]
    ring
  cont := ae_of_all _ fun w => by fun_prop

theorem sides_indep : IndepFun (fun (w : Path) (t : ℝ≥0) => w t) (fun w (t : ℝ≥0) => w (-t)) motion := by
  have m1 : Measurable fun (w : Path) (t : ℝ≥0) => w t := measurable_pi_iff.2 fun t => ev _
  have m2 : Measurable fun (w : Path) (t : ℝ≥0) => w (-t) := measurable_pi_iff.2 fun t => ev _
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [motion, Measure.map_apply join_meas ((m1 hs).inter (m2 ht)),
    Measure.map_apply join_meas (m1 hs), Measure.map_apply join_meas (m2 ht)]
  have h := indepFun_iff_measure_inter_preimage_eq_mul.1 two_indep s t hs ht
  have e1 : (fun (p : Path × Path) (t : ℝ≥0) => later 0 t p.1) = fun p (t : ℝ≥0) => join p t := by
    funext p t
    have h := X_right t.coe_nonneg p
    rw [Real.toNNReal_coe] at h; exact h.symm
  have e2 : (fun (p : Path × Path) (t : ℝ≥0) => later 0 t p.2) = fun p (t : ℝ≥0) => join p (-t) := by
    funext p t
    have h := X_left (neg_nonpos.2 t.coe_nonneg) p
    rw [neg_neg, Real.toNNReal_coe] at h; exact h.symm
  rw [e1, e2] at h
  exact h

theorem two_eq : ∀ᵐ w ∂motion, ∀ t,
    twoSided (fun (t : ℝ≥0) (w : Path) => w t) (fun (t : ℝ≥0) w => w (-t)) t w - t^2 = V w t := by
  filter_upwards [motion_zero] with w hw t
  change w (t.toNNReal:ℝ) + w (-((-t).toNNReal:ℝ)) - t^2 = w t - t^2
  rcases le_total t 0 with h | h
  · rw [Real.toNNReal_of_nonpos h, Real.coe_toNNReal _ (neg_nonneg.2 h), NNReal.coe_zero, hw, neg_neg,
      zero_add]
  · rw [Real.toNNReal_of_nonpos (neg_nonpos.2 h), Real.coe_toNNReal _ h, NNReal.coe_zero, neg_zero, hw,
      add_zero]

/-- w(t) - t² has one maximum point. -/
theorem top_unique : ∀ᵐ w ∂motion, ∃! z, ∀ t, V w t ≤ V w z := by
  filter_upwards [argmax_unique right_brownian left_brownian sides_indep, two_eq] with w h1 h2
  simpa only [h2] using h1

/-- The point where w(t) - t² is largest. -/
def top (w : Path) : ℝ := by
  classical exact if h : ∃ z, ∀ t, V w t ≤ V w z then h.choose else 0

theorem top_spec : ∀ᵐ w ∂motion, (∀ t, V w t ≤ V w (top w)) ∧
    ∀ z, (∀ t, V w t ≤ V w z) → z = top w := by
  filter_upwards [top_unique] with w h
  have h1 : ∃ z, ∀ t, V w t ≤ V w z := h.exists
  have h2 : ∀ t, V w t ≤ V w (top w) := by
    rw [top, dite_eq_left h1]; exact h1.choose_spec
  exact ⟨h2, fun z hz => h.unique hz h2⟩

theorem top_max : ∀ᵐ w ∂motion, ∀ t,
    twoSided (fun (t : ℝ≥0) (w : Path) => w t) (fun (t : ℝ≥0) w => w (-t)) t w - t^2 ≤
    twoSided (fun (t : ℝ≥0) (w : Path) => w t) (fun (t : ℝ≥0) w => w (-t)) (top w) w - (top w)^2 := by
  filter_upwards [top_spec, two_eq] with w h1 h2
  simpa only [h2] using h1.1

theorem top_law : AEMeasurable top motion ∧ ∀ u, motion.real {w | u < top w} = upProb u ∧
    motion.real {w | top w < u} = 1 - upProb u :=
  argmax_law right_brownian left_brownian sides_indep top_max

theorem top_const : MemLp top 2 motion ∧ tautG = 4^(2/3:ℝ) * ∫ w, top w^2 ∂motion := by
  obtain ⟨c, d⟩ := chernoff_constant right_brownian left_brownian sides_indep top_max
  refine ⟨c, ?_⟩
  rw [d, variance_of_integral_eq_zero c.aemeasurable (peak_variance
    (twoSided_peak right_brownian left_brownian sides_indep) top_max).2.1]

/-- The third moment is finite. -/
theorem top_cube : MemLp top 3 motion := by
  have hm : AEMeasurable top motion := top_law.1
  have hlaw := top_law.2
  have hb (u : ℝ) : motion {w | u < |top w|} ≤ ENNReal.ofReal (2*upProb u) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : {w | u < |top w|} = {w | u < top w} ∪ {w | top w < -u} := by
      ext w; simp only [mem_ofPred_eq, mem_union, lt_abs, lt_neg]
    rw [e]
    refine (measureReal_union_le _ _).trans ?_
    rw [(hlaw u).1, (hlaw (-u)).2, upProb_neg]; linarith
  have hm' : AEMeasurable (fun w => |top w|) motion := continuous_abs.measurable.comp_aemeasurable hm
  have h1 := lintegral_rpow_eq_lintegral_meas_lt_mul motion (f := fun w => |top w|)
    (ae_of_all _ fun w => abs_nonneg _) hm' (p := 3) (by norm_num)
  have h2 : ∫⁻ u in Ioi (0:ℝ), motion {w | u < |top w|} * ENNReal.ofReal (u^((3:ℝ)-1)) < ⊤ := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · refine (setLIntegral_mono measurable_const (g := fun _ => 1) fun u hu => ?_).trans_lt (by simp)
      refine mul_le_one prob_le_one (ENNReal.ofReal_le_one.2 ?_)
      exact Real.rpow_le_one hu.1.le hu.2 (by norm_num)
    · have hC := (integrableOn_Ioi_rpow_of_lt (show (-3:ℝ) < -1 by norm_num) one_pos).const_mul
        (2*(96*tailC))
      refine lt_of_le_of_lt (setLIntegral_mono_ae hC.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun u hu => ?_)) hC.lintegral_lt_top
      have hu : 1 < u := hu
      refine (mul_le_mul_left (hb u) _).trans ?_
      rw [← ENNReal.ofReal_mul (by linarith [(upProb_mem u).1])]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := mul_le_mul_of_nonneg_right (upProb_pow hu.le)
        (show 0 ≤ u^((3:ℝ)-1) by positivity)
      rw [mul_assoc, ← Real.rpow_add (by linarith)] at h3
      norm_num at h3 ⊢
      linarith
  have h3 : Integrable (fun w => |top w|^(3:ℝ)) motion := by
    refine (lintegral_ofReal_ne_top_iff_integrable (hm'.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun w => by positivity)).1 ?_
    rw [h1]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2.ne
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by norm_num)).1 ?_
  simpa using h3

/-- The mean of the largest value. -/
theorem top_value : Integrable (fun w => V w (top w)) motion ∧
    ∫ w, V w (top w) ∂motion = 3 * ∫ w, top w^2 ∂motion := by
  have h1 : ∀ᵐ p ∂two, (∀ t, V (join p) t ≤ V (join p) (top (join p))) ∧
      ∀ z, (∀ t, V (join p) t ≤ V (join p) z) → z = top (join p) :=
    ae_of_ae_map join_meas.aemeasurable top_spec
  have h2 : ∀ᵐ p ∂two, top (join p) = Z p ∧ V (join p) (top (join p)) = M p := by
    filter_upwards [h1, Z_top] with p h1 h2
    have := h1.2 (Z p) h2
    exact ⟨this.symm, by rw [← this]; rfl⟩
  have hm : AEStronglyMeasurable (fun w => V w (top w)) motion := by
    have h3 : AEMeasurable (fun w : Path => w (top w)) motion :=
      BrownianRange.eval_joint.comp_aemeasurable (top_law.1.prodMk aemeasurable_id)
    exact (h3.sub (top_law.1.pow_const 2)).aestronglyMeasurable
  have hi : Integrable (fun p => V (join p) (top (join p))) two :=
    M_int.congr (h2.mono fun p h => h.2.symm)
  refine ⟨(integrable_map_measure hm join_meas.aemeasurable).2 hi, ?_⟩
  have e1 : ∫ w, V w (top w) ∂motion = ∫ p, M p ∂two :=
    (integral_map join_meas.aemeasurable hm).trans (integral_congr_ae (h2.mono fun p h => h.2))
  have e2 : ∫ w, top w^2 ∂motion = ∫ p, Z p^2 ∂two :=
    (integral_map join_meas.aemeasurable (top_law.1.pow_const 2).aestronglyMeasurable).trans
      (integral_congr_ae (h2.mono fun p h => by beta_reduce; rw [h.1]))
  rw [e1, e2, mean_max M_int]

/-! ### 0 is not a vertex -/

/-- The sum of the two sides, in the scale of one Brownian motion. -/
def U (t : ℝ≥0) (p : Path × Path) : ℝ := (√2)⁻¹ * (later 0 t p.1 + later 0 t p.2)

theorem U_brownian : IsBrownianReal U two where
  toIsPreBrownianReal := by
    have h₁ := (lift_brownian measurePreserving_fst).toIsPreBrownianReal
    have h₂ := (lift_brownian measurePreserving_snd).toIsPreBrownianReal
    have hG : IsGaussianProcess (fun (t : ℝ≥0) (p : Path × Path) => later 0 t p.1 + later 0 t p.2) two := by
      refine ⟨fun I => ?_⟩
      refine iIndepFun.hasGaussianLaw_fun_add (h₁.isGaussianProcess.hasGaussianLaw I)
        (h₂.isGaussianProcess.hasGaussianLaw I) ?_
      exact two_indep.comp (φ := fun w (i : I) => w i) (ψ := fun w (i : I) => w i)
        (Measurable.of_eval fun i => measurable_pi_apply _)
        (Measurable.of_eval fun i => measurable_pi_apply _)
    have m₁ (t) := (h₁.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have m₂ (t) := (h₂.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    refine (hG.smul fun _ => (√2)⁻¹).isPreBrownianReal_of_covariance (fun t => ?_) fun s t hst => ?_
    · change ∫ p, (√2)⁻¹ * (later 0 t p.1 + later 0 t p.2) ∂two = 0
      rw [integral_const_mul, integral_add (h₁.integrable_eval _) (h₂.integrable_eval _),
        h₁.integral_eval, h₂.integral_eval, add_zero, mul_zero]
    · change cov[fun p => (√2)⁻¹ * (later 0 s p.1 + later 0 s p.2),
        fun p => (√2)⁻¹ * (later 0 t p.1 + later 0 t p.2); two] = s
      have z (s t) : cov[fun p : Path × Path => later 0 s p.1, fun p => later 0 t p.2; two] = 0 :=
        (two_indep.comp (measurable_pi_apply s) (measurable_pi_apply t)).covariance_eq_zero (m₁ s) (m₂ t)
      have c1 : cov[fun p : Path × Path => later 0 s p.1, fun p => later 0 t p.1; two] = s := by
        rw [h₁.covariance_eval, min_eq_left hst]
      have c2 : cov[fun p : Path × Path => later 0 s p.2, fun p => later 0 t p.2; two] = s := by
        rw [h₂.covariance_eval, min_eq_left hst]
      rw [covariance_const_mul_left, covariance_const_mul_right,
        show (fun p : Path × Path => later 0 s p.1 + later 0 s p.2) =
          (fun p => later 0 s p.1) + fun p => later 0 s p.2 from rfl,
        show (fun p : Path × Path => later 0 t p.1 + later 0 t p.2) =
          (fun p => later 0 t p.1) + fun p => later 0 t p.2 from rfl,
        covariance_add_left (m₁ _) (m₂ _) ((m₁ _).add (m₂ _)),
        covariance_add_right (m₁ _) (m₁ _) (m₂ _), covariance_add_right (m₂ _) (m₁ _) (m₂ _),
        z, covariance_comm (fun p : Path × Path => later 0 s p.2), z, c1, c2, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt two_pos.le]
      ring
  cont := ae_of_all _ fun p => by unfold U later; fun_prop

theorem U_cont (p : Path × Path) : Continuous (U · p) := by unfold U later; fun_prop

/-- The sum of the two sides exceeds the parabola near 0. -/
theorem U_large : ∀ᵐ p ∂two, ∃ s : ℝ≥0, (s:ℝ)^2 < later 0 s p.1 + later 0 s p.2 - s^2 := by
  have hm (t) : Measurable (U t) := (((later_measurable _).comp measurable_fst).add
    ((later_measurable _).comp measurable_snd)).const_mul _
  let A (n : ℕ) : Set ℝ := {x | |x| ≤ 2*(1/((n:ℝ)+1))}
  have hA : Tendsto (fun n => γ (A n)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := γ) (s := A)
      (fun n => (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet)
      (fun m n h x (hx : |x| ≤ _) => hx.trans (by
        have := Nat.one_div_le_one_div (α := ℝ) h
        linarith)) ⟨0, measure_ne_top _ _⟩
    have e : ⋂ n, A n = {0} := by
      ext x
      simp only [mem_iInter, mem_singleton_iff]
      constructor
      · intro h
        have h2 := ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2) h
        rw [mul_zero] at h2
        exact abs_eq_zero.1 (le_antisymm h2 (abs_nonneg x))
      · rintro rfl n
        change |(0:ℝ)| ≤ _
        rw [abs_zero]; positivity
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rwa [e, measure_singleton] at h1
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' hA fun n => ?_) bot_le
  let d : ℝ≥0 := ⟨1/((n:ℝ)+1), by positivity⟩
  have hd : 0 < d := by change (0:ℝ) < 1/((n:ℝ)+1); positivity
  have hd' : (0:ℝ) < d := hd
  have hd1 : (d:ℝ) ≤ 1 := by
    change 1/((n:ℝ)+1) ≤ 1
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have hu : (0:ℝ) ≤ 2*(d:ℝ)^2 := by positivity
  have h1 := (U_brownian.isFilteredPreBrownianReal_natural fun t => (hm t).stronglyMeasurable
    ).measure_le_processRunningMax_eq_abs U_cont (fun p => by simp [U, later]) hd hu
  have h2 : {p | ¬ ∃ s : ℝ≥0, (s:ℝ)^2 < later 0 s p.1 + later 0 s p.2 - s^2} ⊆
      {p | 2*(d:ℝ)^2 ≤ processRunningMax U d p}ᶜ := by
    intro p hp
    simp only [mem_ofPred_eq, not_exists, not_lt, mem_compl_iff, not_le] at hp ⊢
    obtain ⟨t, ht, e⟩ := exists_mem_Icc_eq_processRunningMax (U_cont p) d
    rw [← e]
    have h3 := hp t
    have h4 : (t:ℝ) ≤ d := ht.2
    have h5 : (t:ℝ)^2 ≤ (d:ℝ)^2 := pow_le_pow_left₀ t.coe_nonneg h4 2
    unfold U
    rw [inv_mul_lt_iff₀ (by positivity)]
    have h6 : 1 < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    nlinarith [show 0 < (d:ℝ)^2 by positivity]
  have h7 : Measurable (processRunningMax U d) :=
    (OracleCount.Penalised.Extreme.Fast.ScanReflection.adapted_max
      (U_brownian.isFilteredPreBrownianReal_natural fun t => (hm t).stronglyMeasurable) U_cont d).mono
      (Filtration.le _ _) le_rfl
  have m1 : MeasurableSet {p | 2*(d:ℝ)^2 ≤ processRunningMax U d p} := measurableSet_le measurable_const h7
  have m2 : MeasurableSet {p | 2*(d:ℝ)^2 ≤ |U d p|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hm d))
  refine (measure_mono h2).trans ?_
  rw [prob_compl_eq_one_sub m1, h1, ← prob_compl_eq_one_sub m2]
  have he : gaussianReal 0 d = γ.map (fun x => √(d:ℝ) * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt d.2).symm
  have h9 := (U_brownian.hasLaw_eval d).map_eq
  have m3 : MeasurableSet {x : ℝ | |x| < 2*(d:ℝ)^2} := measurableSet_lt (by fun_prop) measurable_const
  have h10 : {p | 2*(d:ℝ)^2 ≤ |U d p|}ᶜ = U d ⁻¹' {x : ℝ | |x| < 2*(d:ℝ)^2} := by ext p; simp
  rw [h10, ← Measure.map_apply (hm d) m3, h9, he, Measure.map_apply (by fun_prop) m3]
  refine measure_mono fun x hx => ?_
  have hx : |√(d:ℝ) * x| < 2*(d:ℝ)^2 := hx
  change |x| ≤ 2*(d:ℝ)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hx
  have h11 : (d:ℝ) ≤ √(d:ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h12 := mul_le_mul_of_nonneg_right h11 (abs_nonneg x)
  by_contra hn
  nlinarith

/-- **0 is not a vertex**, almost surely. -/
theorem zero_free : ∀ᵐ w ∂motion, ¬ Touch w 0 := by
  have h1 : ∀ᵐ w ∂motion, ∃ s : ℝ≥0, 2*(s:ℝ)^2 < w s + w (-s) := by
    have ho : IsOpen {w : Path | ∃ s : ℝ≥0, 2*(s:ℝ)^2 < w s + w (-s)} := by
      rw [ofPred_exists]
      exact isOpen_iUnion fun s => isOpen_lt continuous_const
        ((continuous_eval_const _).add (continuous_eval_const _))
    rw [motion, ae_map_iff join_meas.aemeasurable ho.measurableSet]
    filter_upwards [U_large] with p ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have e1 := X_right s.coe_nonneg p
    have e2 := X_left (neg_nonpos.2 s.coe_nonneg) p
    rw [neg_neg] at e2
    rw [Real.toNNReal_coe] at e1 e2
    change _ < X s p + X (-s) p
    rw [e1, e2]; linarith
  filter_upwards [h1, motion_zero] with w ⟨s, hs⟩ h0 ⟨c, hc⟩
  have h2 := hc s
  have h3 := hc (-s)
  simp only [V, h0] at h2 h3
  linarith

end OracleCount.StringShare
