module
public import GridCounts.GMomentCompareSet
public import GridCounts.GMomentBox
public import GridCounts.GMomentRatio
import Mathlib.Tactic

/-! # Comparing Gaussian moments on a growing grid

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3).
The ratio of the two product densities on the central box is bounded
by exp(1) once the sum of the log ratio bounds is small. The complement
costs at most k² times the union bound over the k increments.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k n : ℕ} {v w : Fin k → ℝ≥0} {m : Fin k → ℝ} {d : ℝ}

theorem moment_compare (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hd : 0 ≤ d) (hd' : d ≤ 1/2) (hn : 0 < n) (hlog : 1 ≤ 4 * log (n:ℝ))
    (hsize : (k:ℝ) * (10*d*(4*log (n:ℝ))^2) ≤ 1)
    (hr : ∀ i, |((v i:ℝ)-w i)/w i| ≤ d) (hm : ∀ i, (m i)^2/(w i:ℝ) ≤ d^2)
    (F : (Fin k → ℝ) → ℝ) (hF : Measurable F) (hf : ∀ z, 0 ≤ F z)
    (hb : ∀ z, F z ≤ (k:ℝ)^2) :
    (∫ z, F z ∂normalProduct 0 w) ≤
      exp 1 * (∫ z, F z ∂normalProduct m v) + (k:ℝ)^2 * ((k:ℝ)*(4/(n:ℝ)^4)) := by
  have hprod (z : Fin k → ℝ) (hz : z ∈ normalBox w n) :
      normalDensity 0 w z ≤ exp 1 * normalDensity m v z := by
    refine (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => gaussianPDFReal_nonneg 0 (w i) (z i))
      (fun i _ => moment_ratio (hv i) (hw i) hd hd' hlog (hz i) (hr i) (hm i))).trans ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← Real.exp_natCast_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsize) (normalDensity_nonneg m v z)
  refine (moment_compare_set hv hw (measurableSet_normalBox w n) (exp_pos 1).le
    hprod F hF hf hb).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (normalBox_tail hw hn) (sq_nonneg _)

end OracleCount.GridCone
