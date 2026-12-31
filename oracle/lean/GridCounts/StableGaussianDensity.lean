module
public import GridCounts.GaussProduct
import Mathlib.Tactic

/-! # Distortion along two opposite increment shifts

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Only the two displaced coordinates need to be bounded.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {i j : Fin k} {u H D : ℝ}

def stableShift (i j : Fin k) (z : ℝ) (t : Fin k) :=
  if t = i then z else if t = j then -z else 0

theorem stableShift_measurable (i j : Fin k) : Measurable (stableShift i j) := by
  refine measurable_pi_iff.mpr fun t => ?_
  unfold stableShift
  split_ifs <;> fun_prop

private theorem stable_exponent {x z : ℝ} (hu : 0 < u)
    (hsmall : 10*D*H + 20*D^2 ≤ u) (hx : |x| ≤ H) (hz : |z| ≤ 3*D) :
    -(x^2)/(2*u) - (-(x+z)^2)/(2*u) ≤ 1/2 := by
  have h₁ : x*z ≤ H*(3*D) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hx hz (abs_nonneg _) ((abs_nonneg _).trans hx))
  have h₂ := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at h₂
  rw [← sub_div,div_le_iff₀ (by positivity)]
  have h₃ : 0 ≤ H*(3*D) :=
    mul_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hz)
  linarith only [hsmall,h₁,h₂,h₃,sq_nonneg D]

theorem stable_density (hu : 0 < u) (hij : i ≠ j) (hsmall : 10*D*H + 20*D^2 ≤ u)
    (v : Fin k → ℝ) (z w : ℝ)
    (hi : |(v+stableShift i j z) i| ≤ H)
    (hj : |(v+stableShift i j z) j| ≤ H)
    (hz : |w-z| ≤ 3*D) :
    normalDensity 0 (fun _ => u.toNNReal) (v+stableShift i j z) ≤
      exp 1 * normalDensity 0 (fun _ => u.toNNReal) (v+stableShift i j w) := by
  let f := fun (a : ℝ) (t : Fin k) => -((v+stableShift i j a) t)^2/(2*u)
  have hs : ∑ t, f z t ≤ 1 + ∑ t, f w t := by
    rw [← sub_le_iff_le_add,← Finset.sum_sub_distrib]
    have hp (t : Fin k) : f z t - f w t ≤
        (if t=i then (1:ℝ)/2 else 0) + (if t=j then (1:ℝ)/2 else 0) := by
      by_cases h₁ : t=i
      · subst t
        have h := stable_exponent hu hsmall hi hz
        simp only [f,Pi.add_apply,stableShift,ite_true,ite_eq_right hij,add_zero] at h ⊢
        rw [show v i+z+(w-z)=v i+w by ring] at h
        exact h
      by_cases h₂ : t=j
      · subst t
        have h := stable_exponent hu hsmall hj (show |-(w-z)| ≤ 3*D by rwa [abs_neg])
        simp only [f,Pi.add_apply,stableShift,ite_true,ite_eq_right hij.symm,zero_add] at h ⊢
        rw [show v j+ -z + -(w-z) = v j+ -w by ring] at h
        exact h
      simp [f,stableShift,h₁,h₂]
    refine (Finset.sum_le_sum (fun t _ => hp t)).trans_eq ?_
    rw [Finset.sum_add_distrib]
    simp
    norm_num
  unfold normalDensity gaussianPDFReal
  simp only [Pi.zero_apply,sub_zero,Real.coe_toNNReal _ hu.le]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,← Real.exp_sum,← Real.exp_sum,
    mul_left_comm (exp 1),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs)
    (Finset.prod_nonneg fun t _ => inv_nonneg.mpr (sqrt_nonneg _))

end OracleCount.GridCone
