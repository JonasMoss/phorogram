module
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # The Gaussian path in natural units

For oracle/notes/ratio-one-general.md, §4, the Gaussian approximation.
Restrict Brownian motion to a grid in the population probability
clock, subtract its value at the left end, and multiply by √T.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure PathGaussian {ι : Type*} (u : ι → ℝ) (a T : ℝ) (G : Measure (ι → ℝ)) : Prop where
  gaussian : IsGaussianProcess (fun i (z : ι → ℝ) => z i) G
  centered : ∀ i, (∫ z, z i ∂G) = 0
  cov : ∀ i j, cov[fun z => z i,fun z => z j; G] = T * (min (u i) (u j) - a)

variable {ι : Type*} [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem path_gaussian_meas (hw : IsBrownianReal W μ) (u : ι → ℝ) (a T : ℝ) :
    AEMeasurable (fun ω i => √T * (W (u i).toNNReal ω - W a.toNNReal ω)) μ := by
  have h := hw.toIsPreBrownianReal
  exact .of_eval fun i => ((h.aemeasurable _).sub (h.aemeasurable _)).const_mul _

theorem path_gaussian {u : ι → ℝ} {a T : ℝ} (hw : IsBrownianReal W μ)
    (ha : 0 ≤ a) (hu : ∀ i, a ≤ u i) (hT : 0 < T) :
    PathGaussian u a T (μ.map (fun ω i => √T * (W (u i).toNNReal ω - W a.toNNReal ω))) := by
  classical
  have h := hw.toIsPreBrownianReal
  have := h.isGaussianProcess.isProbabilityMeasure
  let V := fun ω i => √T * (W (u i).toNNReal ω - W a.toNNReal ω)
  have hm : AEMeasurable V μ := path_gaussian_meas hw u a T
  have hg : IsGaussianProcess (fun i ω => V ω i) μ := by
    refine h.isGaussianProcess.of_isGaussianProcess fun i => ⟨{(u i).toNNReal,a.toNNReal},
      { toFun x := √T * (x ⟨(u i).toNNReal,by simp⟩ - x ⟨a.toNNReal,by simp⟩)
        map_add' x y := by simp only [Pi.add_apply]; ring
        map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
      fun ω => rfl⟩
  refine ⟨⟨fun J => ?_⟩,fun i => ?_,fun i j => ?_⟩
  · have hJ : Measurable (fun z : ι → ℝ => J.restrict z) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    refine ⟨hJ.aemeasurable,?_⟩
    rw [hJ.aemeasurable.map_map_of_aemeasurable hm]
    exact (hg.hasGaussianLaw J).isGaussian_map
  · rw [integral_map hm (measurable_pi_apply i).aestronglyMeasurable]
    unfold V
    rw [integral_const_mul,integral_sub (h.integrable_eval _) (h.integrable_eval _),
      h.integral_eval,h.integral_eval,sub_zero,mul_zero]
  · rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hm]
    have hw2 (s : ℝ≥0) := (h.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    change cov[fun ω => √T * (W (u i).toNNReal - W a.toNNReal) ω,
      fun ω => √T * (W (u j).toNNReal - W a.toNNReal) ω; μ] = _
    rw [covariance_const_mul_left,covariance_const_mul_right]
    rw [covariance_sub_left (hw2 _) (hw2 _) ((hw2 _).sub (hw2 _)),
      covariance_sub_right (hw2 _) (hw2 _) (hw2 _),covariance_sub_right (hw2 _) (hw2 _) (hw2 _)]
    simp only [h.covariance_eval,NNReal.coe_min,Real.coe_toNNReal _ ha,
      Real.coe_toNNReal _ (ha.trans (hu i)),Real.coe_toNNReal _ (ha.trans (hu j)),
      min_eq_right (hu i),min_eq_left (hu j),min_self,sub_self,sub_zero]
    rw [← mul_assoc,← sq,Real.sq_sqrt hT.le]

end OracleCount.GridCone
