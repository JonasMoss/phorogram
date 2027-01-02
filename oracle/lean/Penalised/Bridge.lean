module
public import Penalised.Mean
public import Penalised.Probe
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Tactic

/-! Gaussian decomposition along a single deterministic endpoint probe. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local


private def residual (a : ℝ≥0) (W : Path) (s : ℝ≥0) :=
  W s - (↑(min s a) / (a : ℝ)) * W a

private theorem residual_independent {a : ℝ≥0} (ha : 0 < a) :
    IndepFun (residual a) (fun W : Path => W a / a) wiener := by
  have hB := wiener_brownian.toIsPreBrownianReal
  have hi : IndepFun (residual a) (fun W : Path => fun _ : Unit => W a) wiener := by
    unfold residual
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    · apply hB.isGaussianProcess.of_isGaussianProcess
      rintro (s | _)
      · exact ⟨{s,a},
          { toFun x := x ⟨s, by simp⟩ - (↑(min s a) / (a : ℝ)) * x ⟨a, by simp⟩
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }, by simp⟩
      · exact ⟨{a},
          { toFun x := x ⟨a, by simp⟩
            map_add' x y := by simp
            map_smul' c x := by simp }, by simp⟩
    · intro s
      exact ((ContinuousMap.measurable_eval (s : ℝ)).sub
        ((ContinuousMap.measurable_eval (a : ℝ)).const_mul _)).aemeasurable
    · intro; exact (ContinuousMap.measurable_eval (a : ℝ)).aemeasurable
    intro s _
    have h2 (t : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    rw [covariance_fun_sub_left (h2 s) ((h2 a).const_mul _) (h2 a),
        covariance_const_mul_left,hB.covariance_eval,hB.covariance_eval,min_self,
        div_mul_cancel₀ _ (by positivity),sub_self]
  exact hi.comp measurable_id (show Measurable (fun x : Unit → ℝ => x () / a) by fun_prop)

private def clip (W : Path) : Path := ⟨fun t => W (max t 0), by fun_prop⟩

private theorem clip_ae : clip =ᵐ[wiener] id := by
  have hs := stationary_shift 0
  change ∀ᵐ W ∂wiener, clip W = W
  have hclosed : IsClosed {W | clip W = W} :=
    isClosed_eq (ContinuousMap.continuous_precomp ⟨fun t : ℝ => max t 0, by fun_prop⟩) continuous_id
  rw [← hs.map_eq,ae_map_iff hs.measurable.aemeasurable hclosed.measurableSet]
  filter_upwards with W
  ext t
  simp [clip,shift]

theorem bridge_independent {r : ℝ} (hr : 0 < r) :
    IndepFun (fun W : Path => W - (W r / r) • probe r)
      (fun W : Path => W r / r) wiener := by
  let a : ℝ≥0 := ⟨r,hr.le⟩
  have hi := residual_independent (a := a) (show 0 < a from hr)
  let F := fun W : Path => clip W - (W r / r) • probe r
  have hm : Measurable[MeasurableSpace.comap (residual a) inferInstance] F := by
    let : MeasurableSpace Path := MeasurableSpace.comap (residual a) inferInstance
    have hx : Measurable (residual a) := measurable_iff_comap_le.mpr le_rfl
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    let s : ℝ≥0 := ⟨max t 0, le_max_right _ _⟩
    have he : (fun W => F W t) = (fun W => residual a W s) := by
      ext W
      change W (max t 0) - W r / r * min (max t 0) r =
        W (max t 0) - min (max t 0) r / r * W r
      ring
    rw [he]
    exact (measurable_pi_apply s).comp hx
  have hf : IndepFun F (fun W : Path => W r / r) wiener :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).mp hi)
        (measurable_iff_comap_le.mp hm))
  refine hf.congr ?_ .rfl
  filter_upwards [clip_ae] with W hW
  simp [F,hW]

end OracleCount.Penalised.Local
