module

public import PseudoRegular.WindowNear
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic

open ProbabilityTheory MeasureTheory Matrix WithLp
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- Finite product Gaussian law in grid coordinates is invariant under any
real orthogonal matrix, including an eigenbasis change for a quadratic form. -/
theorem quad_rotation {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hu : U * U.transpose = 1) :
    let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    μ.map U.mulVec = μ := by
  let f : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := U.toEuclideanLin
      norm_map' := by
        intro x
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, star_trivial]
        change (U *ᵥ x.ofLp) ⬝ᵥ U *ᵥ x.ofLp = _
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
          mul_eq_one_comm.mp hu, one_mulVec] }
  let e := f.toLinearIsometryEquiv rfl
  have h := stdGaussian_map e
  rw [← map_pi_eq_stdGaussian] at h
  have hh := congrArg (Measure.map ofLp) h
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hh
  exact hh.trans Measure.map_id

end OracleCount.PseudoRegular
