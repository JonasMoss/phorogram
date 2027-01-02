module
public import GridCounts.StableVisitBias
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! # Exponential moment over all exchange masks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each group contributes its score difference with either sign. Factor
the sum over masks into one hyperbolic cosine per group.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_flip_moment {ι : Type*} [Fintype ι] (x : ι → ℝ) (s : ℝ) :
    (∑ f : ι → Bool, exp (s * ∑ i, if f i then -x i else x i)) ≤
      (2:ℝ)^Fintype.card ι * exp (s^2/2 * ∑ i, (x i)^2) := by
  let F := fun i (b : Bool) => exp (s * if b then -x i else x i)
  have h (i : ι) (_ : i ∈ univ) : ∑ b, F i b ≤ 2 * exp (s^2/2 * (x i)^2) := by
    rw [Fintype.sum_bool,show s^2/2 * (x i)^2 = (s*x i)^2/2 by ring]
    have hc := cosh_le_exp_half_sq (s*x i)
    rw [cosh_eq] at hc
    simp only [F,ite_true,Bool.false_eq_true,ite_false,mul_neg]
    linarith only [hc]
  simp_rw [mul_sum,exp_sum]
  rw [← Fintype.prod_sum F]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun b _ => (exp_pos _).le) h).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ]

end OracleCount.GridCone
