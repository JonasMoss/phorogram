module
public import Penalised.PeakGrid
public import Penalised.Short
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! Two-sided Brownian increments at a deterministic time. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private abbrev Time := Icc (0:ℝ) 1

private def readPath (b : Short) : Time → ℝ := fun x => b x

private theorem read_meas : Measurable readPath :=
  measurable_pi_iff.mpr fun x => ContinuousMap.measurable_eval x

private theorem read_comap : (inferInstance : MeasurableSpace Short) =
    MeasurableSpace.comap readPath inferInstance := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  change (⨆ t : Time, MeasurableSpace.comap (fun b : Short => b t) inferInstance) =
    MeasurableSpace.comap readPath (⨆ t : Time, MeasurableSpace.comap
      (fun b : Time → ℝ => b t) inferInstance)
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]; rfl

-- Finite-dimensional Gaussian uniqueness, following the proof of
-- IsGaussianProcess.isPreBrownianReal_of_covariance in Mathlib (© 2025 Etienne Marion, Apache-2.0).
private theorem same_short {X Y : Path → Short} (mx : Measurable X) (my : Measurable Y)
    (hx : IsGaussianProcess (fun t W => X W t) wiener)
    (hy : IsGaussianProcess (fun t W => Y W t) wiener)
    (hm : ∀ t, (∫ W, X W t ∂wiener) = ∫ W, Y W t ∂wiener)
    (hc : ∀ s t, cov[fun W => X W s, fun W => X W t; wiener] =
      cov[fun W => Y W s, fun W => Y W t; wiener]) :
    wiener.map X = wiener.map Y := by
  let P := fun I : Finset Time => wiener.map (fun W => I.restrict (readPath (Y W)))
  have hY : IsProjectiveLimit (α := fun _ : Time => ℝ) (wiener.map (readPath ∘ Y)) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict (read_meas.comp my)]
    rfl
  have hX : IsProjectiveLimit (α := fun _ : Time => ℝ) (wiener.map (readPath ∘ X)) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict (read_meas.comp mx)]
    change wiener.map (fun W => I.restrict (fun t => X W t)) =
      wiener.map (fun W => I.restrict (fun t => Y W t))
    apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
    rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
    have := (hx.hasGaussianLaw I).isGaussian_map
    have := (hy.hasGaussianLaw I).isGaussian_map
    apply IsGaussian.ext
    · rw [integral_map, integral_map, integral_map, integral_map]
      · simp only [id_eq]
        rw [ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.integral_comp_comm]
        congr 1
        ext i
        rw [eval_integral, eval_integral]
        · exact hm i
        · exact fun _ => (hy.hasGaussianLaw_eval _).integrable
        · exact fun _ => (hx.hasGaussianLaw_eval _).integrable
      all_goals first | fun_prop | exact .of_eval fun _ => hx.aemeasurable _ | exact .of_eval fun _ => hy.aemeasurable _
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
        isPosSemidef_covarianceBilin.isSymm fun x => ?_
      simp only [ContinuousLinearMap.toBilinForm_apply]
      rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
      · congrm ∑ i, ∑ j, _ * ?_
        rw [covariance_map, covariance_map]
        · exact hc i j
        any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
        all_goals first | exact .of_eval fun _ => hx.aemeasurable _ | exact .of_eval fun _ => hy.aemeasurable _
      · exact fun i => ((hy.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two
      · exact fun i => ((hx.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two
  have he := hX.unique hY
  ext E hE
  have hE' : MeasurableSet[MeasurableSpace.comap readPath inferInstance] E := read_comap ▸ hE
  obtain ⟨D,hD,rfl⟩ := hE'
  rw [Measure.map_apply mx hE, Measure.map_apply my hE, ← preimage_comp, ← preimage_comp,
    ← Measure.map_apply (read_meas.comp mx) hD, ← Measure.map_apply (read_meas.comp my) hD, he]

private theorem increment_law {X : Path → Short} (mx : Measurable X)
    (a : ℝ≥0) (f : Time → ℝ≥0) (h : ∀ W t, X W t = W (f t) - W a)
    (hc : ∀ s t, min (f s : ℝ) (f t : ℝ) - min (f s : ℝ) (a : ℝ) -
      min (a : ℝ) (f t : ℝ) + a = min s.val t.val) :
    wiener.map X = wiener.map short := by
  let g := fun t : Time => (⟨t.val,t.2.1⟩ : ℝ≥0)
  have hb := wiener_brownian.toIsPreBrownianReal
  refine same_short mx short_measurable ?_ (hb.isGaussianProcess.comp_right g) ?_ ?_
  · apply hb.isGaussianProcess.of_isGaussianProcess
    intro t
    exact ⟨{f t,a},
      { toFun x := x ⟨f t,by simp⟩ - x ⟨a,by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, by simp [h]⟩
  · intro t
    simp only [h]
    rw [integral_sub (hb.integrable_eval (f t)) (hb.integrable_eval a)]
    exact (congrArg₂ (· - ·) (hb.integral_eval (f t)) (hb.integral_eval a)).trans
      ((sub_zero _).trans (hb.integral_eval (g t)).symm)
  · intro s t
    simp only [h]
    have h2 (u : ℝ≥0) := (hb.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    rw [covariance_fun_sub_fun_sub (h2 (f s)) (h2 a) (h2 (f t)) (h2 a),
      hb.covariance_eval,hb.covariance_eval,hb.covariance_eval,hb.covariance_eval,min_self]
    exact (hc s t).trans (hb.covariance_eval (g s) (g t)).symm

theorem backwards_law_of_one_le (t : ℝ) (ht : 1 ≤ t) :
    wiener.map (backwards t) = wiener.map short := by
  refine increment_law (backwards_measurable t) ⟨t,by linarith⟩
    (fun s => ⟨t - s.val,by linarith [s.2.2]⟩) (fun _ _ => rfl) ?_
  intro x y
  change min (t-x.val) (t-y.val) - min (t-x.val) t - min t (t-y.val) + t = min x.val y.val
  rw [min_eq_left (sub_le_self t x.2.1), min_eq_right (sub_le_self t y.2.1)]
  rcases le_total x.val y.val with h|h
  · rw [min_eq_left h,min_eq_right (by linarith : t-y.val ≤ t-x.val)]; ring
  · rw [min_eq_right h,min_eq_left (by linarith : t-x.val ≤ t-y.val)]; ring

theorem backwards_law (t : ℝ) (ht : 5 ≤ t) :
    wiener.map (backwards t) = wiener.map short :=
  backwards_law_of_one_le t (by linarith)

theorem forwards_law (t : ℝ) (ht : 5 ≤ t) :
    wiener.map (forwards t) = wiener.map short := by
  refine increment_law (forwards_measurable t) ⟨t,by linarith⟩
    (fun s => ⟨t + s.val,by linarith [s.2.1]⟩) (fun _ _ => rfl) ?_
  intro x y
  change min (t+x.val) (t+y.val) - min (t+x.val) t - min t (t+y.val) + t = min x.val y.val
  rw [min_eq_right (le_add_of_nonneg_right x.2.1), min_eq_left (le_add_of_nonneg_right y.2.1),
    ← add_min]
  ring

theorem outward_independent (t : ℝ) (ht : 5 ≤ t) :
    IndepFun (backwards t) (forwards t) wiener := by
  let a : ℝ≥0 := ⟨t,by linarith⟩
  let past (W : Path) (s : Iic a) := W s.val
  let future (W : Path) (s : ℝ≥0) := W (a+s : ℝ≥0) - W a
  have hi : IndepFun past future wiener :=
    (wiener_brownian.toIsPreBrownianReal.indepFun_shift a).symm
  refine (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).mp hi)
      (measurable_iff_comap_le.mp ?_) (measurable_iff_comap_le.mp ?_))
  · let : MeasurableSpace Path := MeasurableSpace.comap past inferInstance
    have hm : Measurable past := measurable_iff_comap_le.mpr le_rfl
    refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
    let u : Iic a := ⟨⟨t-x.val,by linarith [x.2.2]⟩,sub_le_self t x.2.1⟩
    let v : Iic a := ⟨a,le_rfl⟩
    exact ((measurable_pi_apply u).comp hm).sub ((measurable_pi_apply v).comp hm)
  · let : MeasurableSpace Path := MeasurableSpace.comap future inferInstance
    have hm : Measurable future := measurable_iff_comap_le.mpr le_rfl
    refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
    exact (measurable_pi_apply (⟨x,x.2.1⟩ : ℝ≥0)).comp hm

theorem outward (t : ℝ) (ht : 5 ≤ t) (_ht' : t ≤ 7) {E : Set Short} (he : MeasurableSet E) :
    wiener.real ((backwards t ⁻¹' E) ∩ (forwards t ⁻¹' E)) = (wiener.real (short ⁻¹' E))^2 := by
  have hi := (outward_independent t ht).measure_inter_preimage_eq_mul E E he he
  simp only [Measure.real]
  rw [hi,← Measure.map_apply (backwards_measurable t) he,
    ← Measure.map_apply (forwards_measurable t) he, backwards_law t ht, forwards_law t ht,
    Measure.map_apply short_measurable he, ENNReal.toReal_mul,sq]

end OracleCount.Penalised.Local
