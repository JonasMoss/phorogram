module
public import GridCounts.PathGaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-! # Independent increments on the window grid

For oracle/notes/ratio-one-general.md, §4, the Gaussian approximation.
The Gaussian joint law and its covariance determine the law of each
increment and give independence on every ordered list of times.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

namespace PathGaussian

variable {ι : Type*} {u : ι → ℝ} {a T : ℝ} {G : Measure (ι → ℝ)}
  (h : PathGaussian u a T G)

include h

theorem increment_law {i j : ι} (hij : u i ≤ u j) :
    HasLaw (fun z => z j - z i) (gaussianReal 0 (T * (u j - u i)).toNNReal) G := by
  have := h.gaussian.isProbabilityMeasure
  have hs := h.gaussian.hasGaussianLaw_fun_sub (s := j) (t := i)
  have hm (s : ι) := (h.gaussian.hasGaussianLaw_eval s).memLp_two
  refine ⟨hs.aemeasurable,?_⟩
  rw [hs.map_eq_gaussianReal,integral_sub (h.gaussian.hasGaussianLaw_eval j).integrable
    (h.gaussian.hasGaussianLaw_eval i).integrable,h.centered,h.centered,sub_zero,
    ← covariance_self hs.aemeasurable,covariance_fun_sub_fun_sub (hm j) (hm i) (hm j) (hm i),
    h.cov,h.cov,h.cov,h.cov,min_self,min_self,min_eq_right hij,min_eq_left hij]
  congr 2
  ring

theorem increments [Preorder ι] (hu : Monotone u) :
    HasIndepIncrements (fun i (z : ι → ℝ) => z i) G := by
  have := h.gaussian.isProbabilityMeasure
  have hm (s : ι) := (h.gaussian.hasGaussianLaw_eval s).memLp_two
  refine fun n t ht => h.gaussian.hasGaussianLaw_increments.iIndepFun_of_covariance_eq_zero
    fun i j hij => ?_
  have hc (i j : Fin n) (hij : i < j) :
      cov[fun z => z (t i.succ) - z (t i.castSucc),
        fun z => z (t j.succ) - z (t j.castSucc); G] = 0 := by
    have h1 : i.succ ≤ j.succ := (Fin.strictMono_succ hij).le
    have h2 : i.castSucc ≤ j.succ := Fin.le_of_lt h1
    have h3 : i.castSucc ≤ j.castSucc := Fin.le_castSucc_iff.mpr h1
    rw [covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _),h.cov,h.cov,h.cov,h.cov,
      min_eq_left (hu (ht h1)),min_eq_left (hu (ht hij)),min_eq_left (hu (ht h2)),
      min_eq_left (hu (ht h3))]
    ring
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · exact hc i j hlt
  · rw [covariance_comm]
    exact hc j i hgt

end PathGaussian
end OracleCount.GridCone
