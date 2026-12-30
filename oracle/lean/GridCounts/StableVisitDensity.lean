module
public import GridCounts.StableGaussianDensity
import Mathlib.Tactic

/-! # Gaussian density at two choices of one knot height

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The change of exponent depends only on the two increments at the
shifted knot and on the displacement measured in standard deviations.
-/

open Real ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {i j : Fin k} {u κ H : ℝ}

theorem visit_density_ratio (hu : 0 < u) (hij : i ≠ j) (v : Fin k → ℝ) (z w : ℝ) :
    normalDensity 0 (fun _ => u.toNNReal) (v+stableShift i j z) =
      exp ((((v+stableShift i j z) i - (v+stableShift i j z) j)*(w-z) + (w-z)^2)/u) *
        normalDensity 0 (fun _ => u.toNNReal) (v+stableShift i j w) := by
  let f (a : ℝ) (t : Fin k) := -((v+stableShift i j a) t)^2/(2*u)
  have hs : ∑ t, f z t - ∑ t, f w t =
      (((v+stableShift i j z) i - (v+stableShift i j z) j)*(w-z) + (w-z)^2)/u := by
    have ht (t : Fin k) : f z t - f w t =
        (if t = i then f z i - f w i else 0) + (if t = j then f z j - f w j else 0) := by
      by_cases h₁ : t = i
      · subst t
        simp [hij]
      by_cases h₂ : t = j
      · subst t
        simp [hij.symm]
      simp [f,stableShift,h₁,h₂]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun t _ => ht t)]
    simp [Finset.sum_add_distrib,f,stableShift,hij.symm]
    ring
  unfold normalDensity gaussianPDFReal
  simp only [Pi.zero_apply,sub_zero,Real.coe_toNNReal _ hu.le]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,← Real.exp_sum,← Real.exp_sum,
    mul_left_comm (exp (_ / u)),← Real.exp_add,← hs,sub_add_cancel]

theorem visit_density_shift (hu : 0 < u) (hij : i ≠ j) (v : Fin k → ℝ) (z w : ℝ)
    (hi : |(v+stableShift i j z) i| ≤ H*√u) (hj : |(v+stableShift i j z) j| ≤ H*√u)
    (hz : |w-z| ≤ κ*√u) :
    normalDensity 0 (fun _ => u.toNNReal) (v+stableShift i j z) ≤
      exp (2*κ*H + κ^2) * normalDensity 0 (fun _ => u.toNNReal) (v+stableShift i j w) := by
  rw [visit_density_ratio hu hij v z w]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((div_le_iff₀ hu).mpr ?_))
    (normalDensity_nonneg _ _ _)
  have hd := (abs_sub _ _).trans (add_le_add hi hj)
  have hl := mul_le_mul hd hz (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [← abs_mul] at hl
  have hq := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hq
  refine (add_le_add ((le_abs_self _).trans hl) hq).trans_eq ?_
  linear_combination (2*κ*H + κ^2) * Real.sq_sqrt hu.le

end OracleCount.GridCone
