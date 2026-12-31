module
public import GridCounts.GaussProduct
import Mathlib.Tactic

/-! # Opposite translations of an independent Gaussian vector

For oracle/notes/ratio-one-general.md, §5, Step 3a(c).
The two changes of exponent have opposite linear parts. One of the
translated densities therefore loses at most the quadratic term.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {v : Fin k → ℝ≥0} {E : Set (Fin k → ℝ)}

theorem normalDensity_opposite (m u δ : Fin k → ℝ)
    (hδ : ∑ t, (δ t)^2 / (2*(v t:ℝ)) ≤ 1) :
    normalDensity m v u ≤
      exp 1 * (normalDensity m v (u+δ) + normalDensity m v (u-δ)) := by
  let L := fun x : Fin k → ℝ => ∑ t, -(x t - m t)^2 / (2*(v t:ℝ))
  have hsum : L (u+δ) + L (u-δ) + 2*(∑ t, (δ t)^2 / (2*(v t:ℝ))) = 2*L u := by
    unfold L
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have hu {x} (hx : L u ≤ 1 + L x) :
      normalDensity m v u ≤ exp 1 * normalDensity m v x := by
    unfold normalDensity gaussianPDFReal
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
      ← Real.exp_sum, mul_left_comm (exp 1), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (Finset.prod_nonneg fun t _ =>
      inv_nonneg.mpr (sqrt_nonneg _))
  rcases le_total (L (u-δ)) (L (u+δ)) with h|h
  · exact (hu (x := u+δ) (by linarith only [hsum,hδ,h])).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (normalDensity_nonneg _ _ _))
        (exp_pos _).le)
  · exact (hu (x := u-δ) (by linarith only [hsum,hδ,h])).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (normalDensity_nonneg _ _ _))
        (exp_pos _).le)

private theorem normalProduct_translate (m : Fin k → ℝ) (hv : ∀ t, 0 < v t)
    (hE : MeasurableSet E) (δ : Fin k → ℝ) :
    (∫⁻ u in E, ENNReal.ofReal (normalDensity m v (u+δ))) =
      normalProduct m v {u | u-δ ∈ E} := by
  let S := {u | u-δ ∈ E}
  have hS : MeasurableSet S := hE.preimage (measurable_id.sub_const δ)
  let f := fun u => ENNReal.ofReal (normalDensity m v u)
  rw [normalProduct_eq_withDensity m hv, withDensity_apply _ hS,
    ← lintegral_indicator hS, ← lintegral_add_right_eq_self (S.indicator f) δ,
    ← lintegral_indicator hE]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ E <;> simp [S,f,hu,Set.indicator]

theorem normalProduct_opposite (m : Fin k → ℝ) (hv : ∀ t, 0 < v t)
    (hE : MeasurableSet E) (δ : Fin k → ℝ)
    (hδ : ∑ t, (δ t)^2 / (2*(v t:ℝ)) ≤ 1) :
    normalProduct m v E ≤ ENNReal.ofReal (exp 1) *
      (normalProduct m v {u | u+δ ∈ E} + normalProduct m v {u | u-δ ∈ E}) := by
  have h₁ := normalProduct_translate m hv hE (-δ)
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at h₁
  rw [← h₁, ← normalProduct_translate m hv hE, add_comm]
  have hm : Measurable (fun u => ENNReal.ofReal (normalDensity m v (u+δ))) :=
    ((measurable_normalDensity m v).comp (measurable_id.add_const δ)).ennreal_ofReal
  rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    normalProduct_eq_withDensity m hv, withDensity_apply _ hE]
  refine lintegral_mono fun u => ?_
  simpa only [ENNReal.ofReal_mul (exp_pos 1).le,
    ENNReal.ofReal_add (normalDensity_nonneg _ _ _) (normalDensity_nonneg _ _ _)] using
      ENNReal.ofReal_le_ofReal (normalDensity_opposite m u δ hδ)

end OracleCount.GridCone
