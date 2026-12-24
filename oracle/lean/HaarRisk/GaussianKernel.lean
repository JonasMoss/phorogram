module

public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! Canonical centered Gaussian processes for an arbitrary covariance kernel.
The finite-dimensional construction generalizes Mathlib's
BrownianReal.projectiveFamily to arbitrary index types and covariance matrices. -/
open MeasureTheory ProbabilityTheory WithLp Set
open scoped Classical RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {I : Type*}

def kernelMatrix (k : I → I → ℝ) (J : Finset I) : Matrix J J ℝ :=
  Matrix.of fun i j => k i.val j.val

def kernelMarginal (k : I → I → ℝ) (J : Finset I) : Measure (J → ℝ) :=
  (multivariateGaussian 0 (kernelMatrix k J)).map (MeasurableEquiv.toLp 2 (J → ℝ)).symm

instance kernelMarginal_gaussian (k : I → I → ℝ) (J : Finset I) :
    IsGaussian (kernelMarginal k J) := by
  rw [kernelMarginal,
    show ⇑(MeasurableEquiv.toLp 2 (J → ℝ)).symm = ⇑(EuclideanSpace.equiv J ℝ) from rfl]
  infer_instance

variable {k : I → I → ℝ}
  (hk : ∀ J : Finset I, (Matrix.of fun s t : J => k s.val t.val).PosSemidef)

theorem kernelMarginal_centered (k : I → I → ℝ) (J : Finset I) (i : J) :
    (∫ x, x i ∂kernelMarginal k J) = 0 := by
  have h : (∫ x, x ∂kernelMarginal k J) = 0 := by
    rw [kernelMarginal, integral_map_equiv]
    change (∫ x, ofLp x ∂multivariateGaussian 0 (kernelMatrix k J)) = _
    rw [← PiLp.coe_continuousLinearEquiv 2 ℝ,ContinuousLinearEquiv.integral_comp_id_comm,
      integral_id_multivariateGaussian,map_zero]
  conv => enter [1,2]; change fun x => ContinuousLinearMap.proj (R := ℝ) i x
  rw [ContinuousLinearMap.integral_comp_id_comm,h,map_zero]
  exact IsGaussian.integrable_id

include hk in
theorem kernelMarginal_cov (J : Finset I) (i j : J) :
    cov[fun x => x i, fun x => x j; kernelMarginal k J] = k i.val j.val := by
  rw [kernelMarginal,covariance_map_equiv]
  exact covariance_eval_multivariateGaussian (μ := 0) (hk J) i j

include hk in
theorem kernelMarginal_projective :
    IsProjectiveMeasureFamily (α := fun _ => ℝ) (kernelMarginal k) := by
  intro J L hL
  nth_rw 2 [kernelMarginal]
  rw [Measure.map_map]
  · have h : (Finset.restrict₂ (π := fun _ => ℝ) hL ∘ (MeasurableEquiv.toLp 2 (J → ℝ)).symm) =
        ofLp ∘ (EuclideanSpace.restrict₂ hL) := by ext; simp
    have h' : MeasurePreserving ofLp (multivariateGaussian 0 (kernelMatrix k L))
        (kernelMarginal k L) := ⟨by fun_prop,rfl⟩
    rw [h]
    exact (h'.comp (measurePreserving_restrict₂_multivariateGaussian
      (μ := 0) (S := kernelMatrix k J) (hk J) hL)).map_eq.symm
  · exact Finset.measurable_restrict₂ _
  · fun_prop

/-- Canonical law on the coordinate space equipped with its product σ-algebra. -/
def gaussianLaw (k : I → I → ℝ) : Measure (I → ℝ) :=
  if h : ∀ J : Finset I, (Matrix.of fun s t : J => k s.val t.val).PosSemidef then
    projectiveLimit (α := fun _ => ℝ) (kernelMarginal k) (kernelMarginal_projective h)
  else 0

include hk

theorem gaussianLaw_prob : IsProbabilityMeasure (gaussianLaw k) := by
  rw [gaussianLaw,dite_eq_left hk]
  infer_instance

theorem gaussianLaw_limit :
    IsProjectiveLimit (α := fun _ => ℝ) (gaussianLaw k) (kernelMarginal k) := by
  rw [gaussianLaw,dite_eq_left hk]
  exact isProjectiveLimit_projectiveLimit _

theorem gaussianLaw_gaussian :
    IsGaussianProcess (fun i (x : I → ℝ) => x i) (gaussianLaw k) := by
  constructor
  intro J
  refine ⟨(J.measurable_restrict (X := fun _ => ℝ)).aemeasurable,?_⟩
  change IsGaussian ((gaussianLaw k).map J.restrict)
  rw [gaussianLaw_limit hk J]
  infer_instance

theorem gaussianLaw_centered (i : I) : (∫ x, x i ∂gaussianLaw k) = 0 := by
  let J : Finset I := {i}
  let u : J := ⟨i,by simp [J]⟩
  have he := kernelMarginal_centered k J u
  rw [← gaussianLaw_limit hk J, integral_map (J.measurable_restrict (X := fun _ => ℝ)).aemeasurable
    (measurable_pi_apply u).aestronglyMeasurable] at he
  exact he

theorem gaussianLaw_cov (i j : I) :
    cov[fun x => x i, fun x => x j; gaussianLaw k] = k i j := by
  let J : Finset I := {i,j}
  let u : J := ⟨i,by simp [J]⟩
  let v : J := ⟨j,by simp [J]⟩
  have he := kernelMarginal_cov hk J u v
  rw [← gaussianLaw_limit hk J, covariance_map (measurable_pi_apply u).aestronglyMeasurable
    (measurable_pi_apply v).aestronglyMeasurable (J.measurable_restrict (X := fun _ => ℝ)).aemeasurable] at he
  exact he

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : I → Ω → ℝ}

private theorem marginal_eq (hX : IsGaussianProcess X μ)
    (h0 : ∀ i, (∫ ω, X i ω ∂μ) = 0) (hc : ∀ i j, cov[X i,X j; μ] = k i j)
    (J : Finset I) :
    μ.map (fun ω => J.restrict (X · ω)) = kernelMarginal k J := by
  let Y := fun ω => J.restrict (X · ω)
  let Z := fun ω => toLp 2 (Y ω)
  have hY : HasGaussianLaw Y μ := hX.hasGaussianLaw J
  have hZ : HasGaussianLaw Z μ :=
    hY.map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm.toContinuousLinearMap
  have := hZ.isGaussian_map
  have he : μ.map Z = multivariateGaussian 0 (kernelMatrix k J) := by
    apply IsGaussian.ext
    · simp only [id_eq,integral_id_multivariateGaussian]
      ext i
      change EuclideanSpace.proj i (∫ x, x ∂μ.map Z) = 0
      rw [← ContinuousLinearMap.integral_comp_id_comm (μ := μ.map Z) IsGaussian.integrable_id (EuclideanSpace.proj (𝕜 := ℝ) i),
        integral_map hZ.aemeasurable (EuclideanSpace.proj i).continuous.aestronglyMeasurable]
      exact h0 i.val
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov,covarianceBilin_apply_eq_cov]
    · have ev (u : J) : (fun x => ⟪(EuclideanSpace.basisFun J ℝ).toBasis u, x⟫) =
          fun x => x u := by ext; simp [PiLp.inner_apply]
      rw [ev,ev,covariance_eval_multivariateGaussian (S := kernelMatrix k J) (hk J),
        covariance_map (by fun_prop) (by fun_prop) hZ.aemeasurable]
      exact hc i.val j.val
    all_goals exact IsGaussian.memLp_two_id
  rw [kernelMarginal,← he,AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]
  rfl

/-- Finite-dimensional Gaussian laws identify the law on the product σ-algebra. -/
theorem gaussianLaw_unique (hX : IsGaussianProcess X μ) (hm : ∀ i, Measurable (X i))
    (h0 : ∀ i, (∫ ω, X i ω ∂μ) = 0) (hc : ∀ i j, cov[X i,X j; μ] = k i j) :
    μ.map (fun ω i => X i ω) = gaussianLaw k := by
  refine IsProjectiveLimit.unique ?_ (gaussianLaw_limit hk)
  intro J
  rw [Measure.map_map J.measurable_restrict (Measurable.of_eval hm)]
  exact marginal_eq hk hX h0 hc J

end OracleCount.HaarRisk
