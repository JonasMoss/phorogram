module

public import PseudoRegular.BrownianWindow
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

local notation "I" => unitInterval

def bridgeNoise (W : ℝ≥0 → Ω → ℝ) (u : I) (ω : Ω) : ℝ :=
  W u.val.toNNReal ω - u.val * W 1 ω

theorem bridgeNoise_gaussian (h : IsPreBrownianReal W P) :
    IsGaussianProcess (bridgeNoise W) P := by
  apply h.isGaussianProcess.of_isGaussianProcess
  intro u
  refine ⟨{u.val.toNNReal,1},
    { toFun := fun x => x ⟨u.val.toNNReal,by simp⟩ - u.val * x ⟨1,by simp⟩
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }, ?_⟩
  intro ω
  rfl

theorem bridgeNoise_mean (h : IsPreBrownianReal W P) (u : I) :
    ∫ ω, bridgeNoise W u ω ∂P = 0 := by
  unfold bridgeNoise
  rw [integral_sub (h.integrable_eval _) ((h.integrable_eval _).const_mul _),
    integral_const_mul,h.integral_eval,h.integral_eval]
  ring

theorem bridgeNoise_cov (h : IsPreBrownianReal W P) {u v : I} (huv : u ≤ v) :
    cov[bridgeNoise W u,bridgeNoise W v;P] = u.val * (1-v.val) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have ht : v.val.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_mono v.property.2
  have hs := Real.toNNReal_mono (show u.val ≤ v.val from huv)
  unfold bridgeNoise
  rw [covariance_fun_sub_fun_sub]
  · simp only [covariance_const_mul_left,covariance_const_mul_right,h.covariance_fun_eval,
      min_eq_left hs,min_eq_left (hs.trans ht),min_eq_right ht,min_self,
      Real.coe_toNNReal _ u.property.1,Real.coe_toNNReal _ v.property.1,NNReal.coe_one]
    ring
  all_goals first
    | exact (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    | exact (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul _

/-- Innovation coefficient from an earlier observation u to a later one v. -/
def bridgeCoeff (u v : I) := (1-v.val)/(1-u.val)

def bridgeInnovation (W : ℝ≥0 → Ω → ℝ) (u v : I) (ω : Ω) :=
  bridgeNoise W v ω - bridgeCoeff u v * bridgeNoise W u ω

theorem bridgeInnovation_gaussian (h : IsPreBrownianReal W P) (u v : I) :
    HasGaussianLaw (fun ω => (bridgeNoise W u ω, bridgeInnovation W u v ω)) P := by
  let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (x.1, x.2 - bridgeCoeff u v*x.1)
      map_add' := by intros; ext <;> simp; ring
      map_smul' := by intros; ext <;> simp; ring }
  exact ((bridgeNoise_gaussian h).hasGaussianLaw_prodMk (s := u) (t := v)).map_fun T

theorem bridgeInnovation_orthogonal (h : IsPreBrownianReal W P) {u v : I}
    (huv : u < v) : cov[bridgeNoise W u,bridgeInnovation W u v;P] = 0 := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have h0 : 0 < 1-u.val := sub_pos.mpr (lt_of_lt_of_le huv v.property.2)
  have hB := bridgeNoise_gaussian h
  unfold bridgeInnovation
  rw [covariance_fun_sub_right,covariance_const_mul_right,bridgeNoise_cov h huv.le,
    bridgeNoise_cov h (le_refl u),bridgeCoeff]
  · field_simp
    ring
  all_goals first
    | exact (hB.hasGaussianLaw_eval _).memLp_two
    | exact (hB.hasGaussianLaw_eval _).memLp_two.const_mul _

theorem bridgeNoise_law (h : IsPreBrownianReal W P) (u : I) :
    P.map (bridgeNoise W u) = gaussianReal 0 (u.val * (1-u.val)).toNNReal := by
  have hX := (bridgeNoise_gaussian h).hasGaussianLaw_eval u
  have := h.isGaussianProcess.isProbabilityMeasure
  rw [hX.map_eq_gaussianReal,bridgeNoise_mean h,← covariance_self hX.aemeasurable,
    bridgeNoise_cov h le_rfl]

theorem bridgeInnovation_law (h : IsPreBrownianReal W P) {u v : I} (huv : u < v) :
    P.map (bridgeInnovation W u v) =
      gaussianReal 0 ((v.val-u.val)*bridgeCoeff u v).toNNReal := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hB := bridgeNoise_gaussian h
  have hX := hB.hasGaussianLaw_eval u
  have hV := hB.hasGaussianLaw_eval v
  have hY : HasGaussianLaw (bridgeInnovation W u v) P :=
    (bridgeInnovation_gaussian h u v).map_fun (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hμ : ∫ ω, bridgeInnovation W u v ω ∂P = 0 := by
    unfold bridgeInnovation
    rw [integral_sub hV.integrable (hX.integrable.const_mul _),integral_const_mul,
      bridgeNoise_mean h,bridgeNoise_mean h]
    ring
  have he := bridgeInnovation_orthogonal h huv
  have hc : cov[bridgeInnovation W u v,bridgeInnovation W u v;P] =
      cov[bridgeNoise W v,bridgeInnovation W u v;P] := by
    change cov[fun ω => bridgeNoise W v ω - bridgeCoeff u v * bridgeNoise W u ω,
      bridgeInnovation W u v;P] = _
    rw [covariance_fun_sub_left,covariance_const_mul_left,he,mul_zero,sub_zero]
    all_goals first | exact hV.memLp_two | exact hY.memLp_two | exact hX.memLp_two.const_mul _
  rw [hY.map_eq_gaussianReal,hμ,← covariance_self hY.aemeasurable,hc,covariance_comm]
  unfold bridgeInnovation
  rw [covariance_fun_sub_left,covariance_const_mul_left,bridgeNoise_cov h le_rfl,
    bridgeNoise_cov h huv.le]
  · have h0 : 0 < 1-u.val := sub_pos.mpr (lt_of_lt_of_le huv v.property.2)
    congr 2
    unfold bridgeCoeff
    field_simp
    ring
  all_goals first | exact hV.memLp_two | exact hX.memLp_two.const_mul _

/-- The bridge value and the subsequent innovation are independent centered normals. -/
theorem bridgeInnovation_pair (h : IsPreBrownianReal W P) {u v : I} (huv : u < v) :
    P.map (fun ω => (bridgeNoise W u ω,bridgeInnovation W u v ω)) =
      (gaussianReal 0 (u.val * (1-u.val)).toNNReal).prod
        (gaussianReal 0 ((v.val-u.val)*bridgeCoeff u v).toNNReal) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hXY := bridgeInnovation_gaussian h u v
  have hY : HasGaussianLaw (bridgeInnovation W u v) P :=
    hXY.map_fun (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hi := hXY.indepFun_of_covariance_eq_zero (bridgeInnovation_orthogonal h huv)
  rw [hi.map_prod_eq_prod_map_map ((bridgeNoise_gaussian h).aemeasurable u) hY.aemeasurable,
    bridgeNoise_law h,bridgeInnovation_law h huv]

end OracleCount.PseudoRegular
