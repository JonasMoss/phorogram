import TautRange.Upper

/-! # The two-sided Brownian motion as a random continuous path

`motion` is the law of a two-sided Brownian motion on the space of continuous paths. It does not
change if the path is seen from another point (`see_law`), or if it is stretched (`stretch_law`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringShare
open OracleCount.TautString TautRange GrownNoise
open OracleCount.Penalised.Local (wiener wiener_brownian Path)

section
variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}

/-- Centred Gaussian processes with the same covariances have the same law. -/
theorem gauss_law_eq {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ} (h1 : IsGaussianProcess X P)
    (h2 : IsGaussianProcess Y Q) (m1 : ∀ t, ∫ ω, X t ω ∂P = 0) (m2 : ∀ t, ∫ ω, Y t ω ∂Q = 0)
    (hc : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; Q]) (hX : ∀ t, Measurable (X t))
    (hY : ∀ t, Measurable (Y t)) : P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  have p1 := h1.isProbabilityMeasure
  have p2 := h2.isProbabilityMeasure
  have mX : Measurable fun ω t => X t ω := measurable_pi_iff.2 hX
  have mY : Measurable fun ω t => Y t ω := measurable_pi_iff.2 hY
  have i1 : IsProbabilityMeasure (P.map fun ω t => X t ω) :=
    (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure (Q.map fun ω t => Y t ω) :=
    (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).2 inferInstance
  refine IsProjectiveLimit.unique (P := fun I : Finset ι => Q.map fun ω (i : I) => Y i ω)
    (fun I => ?_) fun I => ?_
  · rw [Measure.map_map (by fun_prop) mX]
    change P.map (fun ω (i : I) => X i ω) = Q.map fun ω (i : I) => Y i ω
    apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
    rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
    have g1 : IsGaussian (P.map fun ω (i : I) => X i ω) := (h1.hasGaussianLaw I).isGaussian_map
    have g2 : IsGaussian (Q.map fun ω (i : I) => Y i ω) := (h2.hasGaussianLaw I).isGaussian_map
    have a1 : Measurable fun ω (i : I) => X i ω := measurable_pi_iff.2 fun i => hX i
    have a2 : Measurable fun ω (i : I) => Y i ω := measurable_pi_iff.2 fun i => hY i
    apply IsGaussian.ext
    · have c : Continuous (PiLp.continuousLinearEquiv 2 ℝ fun _ : I => ℝ).symm := by fun_prop
      rw [integral_map c.aemeasurable aestronglyMeasurable_id,
        integral_map c.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq]
      rw [integral_map a1.aemeasurable c.aestronglyMeasurable,
        integral_map a2.aemeasurable c.aestronglyMeasurable]
      rw [ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.integral_comp_comm]
      congr 1
      funext i
      rw [eval_integral fun i => (h1.hasGaussianLaw_eval _).integrable,
        eval_integral fun i => (h2.hasGaussianLaw_eval _).integrable]
      exact (m1 i).trans (m2 i).symm
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
        isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
      simp only [ContinuousLinearMap.toBilinForm_apply]
      rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
      · congrm ∑ i, ∑ j, _ * ?_
        rw [covariance_map (measurable_pi_apply _).aestronglyMeasurable
            (measurable_pi_apply _).aestronglyMeasurable a1.aemeasurable,
          covariance_map (measurable_pi_apply _).aestronglyMeasurable
            (measurable_pi_apply _).aestronglyMeasurable a2.aemeasurable]
        exact hc i j
      · exact fun i ↦ (g2.hasGaussianLaw_id.eval i).memLp_two
      · exact fun i ↦ (g1.hasGaussianLaw_id.eval i).memLp_two
  · rw [Measure.map_map (by fun_prop) mY]; rfl
end

theorem path_law_ext {P Q : Measure Path} (h : P.map (fun w (t : ℝ) => w t) =
    Q.map fun w (t : ℝ) => w t) : P = Q := by
  have e : ContinuousMap.measurableSpace (X := ℝ) (Y := ℝ) =
      MeasurableSpace.comap (fun (w : Path) (t : ℝ) => w t) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]; rfl
  have hm : Measurable fun (w : Path) (t : ℝ) => w t :=
    measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t
  ext s hs
  obtain ⟨u, hu, rfl⟩ : ∃ u, MeasurableSet u ∧ (fun (w : Path) (t : ℝ) => w t) ⁻¹' u = s := by
    have hs' : MeasurableSet[ContinuousMap.measurableSpace] s := hs
    rw [e] at hs'; exact hs'
  rw [← Measure.map_apply hm hu, h, Measure.map_apply hm hu]

/-- The covariance of the two-sided Brownian motion. -/
def K (s t : ℝ) : ℝ := (|s| + |t| - |s-t|)/2

theorem K_eq (s t : ℝ) :
    min (max s 0) (max t 0) + min (max (-s) 0) (max (-t) 0) = K s t := by
  unfold K
  rcases le_total s 0 with h | h <;> rcases le_total t 0 with h' | h' <;>
    rcases le_total s t with h'' | h'' <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h, h', h'', sub_nonneg, sub_nonpos, max_eq_left,
      max_eq_right, neg_nonneg, neg_nonpos, min_eq_left, min_eq_right, min_self, neg_le_neg_iff] <;>
    linarith

/-- The two-sided path as a continuous function. -/
def join (p : Path × Path) : Path := ⟨(X · p), X_cont p⟩

theorem X_meas (t : ℝ) : Measurable (X t) :=
  ((later_measurable _).comp measurable_fst).add ((later_measurable _).comp measurable_snd)

theorem join_meas : Measurable join := ContinuousMap.measurable_iff_eval.2 X_meas

/-- The law of the two-sided Brownian motion. -/
def motion : Measure Path := two.map join

instance : IsProbabilityMeasure motion :=
  (Measure.isProbabilityMeasure_map_iff join_meas.aemeasurable).2 inferInstance

theorem ev (t : ℝ) : Measurable fun w : Path => w t := ContinuousMap.measurable_eval t

theorem gauss_X : IsGaussianProcess X two :=
  twoSided_gaussian (lift_brownian measurePreserving_fst).toIsPreBrownianReal
    (lift_brownian measurePreserving_snd).toIsPreBrownianReal two_indep

theorem motion_gauss : IsGaussianProcess (fun (t : ℝ) (w : Path) => w t) motion where
  hasGaussianLaw I := by
    have hm : Measurable fun (w : Path) => I.restrict fun t => w t :=
      measurable_pi_iff.2 fun i => ev i
    refine ⟨hm.aemeasurable, ?_⟩
    change IsGaussian (motion.map fun (w : Path) => I.restrict fun t => w t)
    rw [motion, Measure.map_map hm join_meas]
    exact (gauss_X.hasGaussianLaw I).isGaussian_map

theorem motion_mean (t : ℝ) : ∫ w, w t ∂motion = 0 := by
  rw [motion, integral_map join_meas.aemeasurable (ev t).aestronglyMeasurable]
  have h1 := (lift_brownian measurePreserving_fst).toIsPreBrownianReal
  have h2 := (lift_brownian measurePreserving_snd).toIsPreBrownianReal
  change ∫ p, later 0 _ p.1 + later 0 _ p.2 ∂two = 0
  rw [integral_add (h1.integrable_eval _) (h2.integrable_eval _), h1.integral_eval, h2.integral_eval,
    add_zero]

theorem motion_cov (s t : ℝ) : cov[fun w : Path => w s, fun w => w t; motion] = K s t := by
  rw [motion, covariance_map (ev s).aestronglyMeasurable (ev t).aestronglyMeasurable
    join_meas.aemeasurable, ← K_eq]
  exact twoSided_cov (lift_brownian measurePreserving_fst).toIsPreBrownianReal
    (lift_brownian measurePreserving_snd).toIsPreBrownianReal two_indep s t

/-- The path seen from x. -/
def see (x : ℝ) (w : Path) : Path := ⟨fun s => w (x+s) - w x, by fun_prop⟩

/-- The path in units of l. -/
def stretch (l : ℝ) (w : Path) : Path := ⟨fun s => (√l)⁻¹ * w (l*s), by fun_prop⟩

theorem L2 (t : ℝ) : MemLp (fun w : Path => w t) 2 motion :=
  (motion_gauss.hasGaussianLaw_eval t).memLp_two

theorem see_meas (x : ℝ) : Measurable (see x) :=
  ContinuousMap.measurable_iff_eval.2 fun s => (ev _).sub (ev _)

/-- **The law does not change if the path is seen from another point.** -/
theorem see_law (x : ℝ) : MeasurePreserving (see x) motion motion := by
  refine ⟨see_meas x, path_law_ext ?_⟩
  rw [Measure.map_map (measurable_pi_iff.2 ev) (see_meas x)]
  refine gauss_law_eq (X := fun s (w : Path) => w (x+s) - w x) (motion_gauss.shift x) motion_gauss
    (fun t => ?_) motion_mean (fun s t => ?_) (fun t => (ev _).sub (ev _)) ev
  · rw [integral_sub ((L2 _).integrable one_le_two) ((L2 _).integrable one_le_two), motion_mean,
      motion_mean, sub_zero]
  · rw [covariance_fun_sub_fun_sub (L2 _) (L2 _) (L2 _) (L2 _)]
    simp only [motion_cov, K]
    rw [show x+s-(x+t) = s-t by ring, show x+s-x = s by ring, show x-(x+t) = -t by ring, sub_self,
      abs_neg, abs_zero]
    ring

theorem stretch_meas (l : ℝ) : Measurable (stretch l) :=
  ContinuousMap.measurable_iff_eval.2 fun s => (ev _).const_mul _

/-- **Brownian scaling.** -/
theorem stretch_law {l : ℝ} (hl : 0 < l) : MeasurePreserving (stretch l) motion motion := by
  refine ⟨stretch_meas l, path_law_ext ?_⟩
  rw [Measure.map_map (measurable_pi_iff.2 ev) (stretch_meas l)]
  refine gauss_law_eq (X := fun (s : ℝ) (w : Path) => (√l)⁻¹ * w (l*s))
    ((motion_gauss.comp_right (l * ·)).smul fun _ => (√l)⁻¹) motion_gauss
    (fun t => ?_) motion_mean (fun s t => ?_) (fun t => (ev _).const_mul _) ev
  · rw [integral_const_mul, motion_mean, mul_zero]
  · rw [covariance_const_mul_left, covariance_const_mul_right, motion_cov, motion_cov]
    unfold K
    rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_pos hl, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hl.le]
    field_simp

/-- The path vanishes at 0. -/
theorem motion_zero : ∀ᵐ w ∂motion, w 0 = 0 := by
  rw [motion, ae_map_iff join_meas.aemeasurable (measurableSet_eq_fun (ev 0) measurable_const)]
  exact ae_of_all _ X_zero

end OracleCount.StringShare
