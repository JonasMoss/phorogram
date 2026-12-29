module
public import GridCounts.GaussProduct
import Mathlib.Tactic

/-! # Transferring a bounded moment between two product laws

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3).
A density comparison is needed only on a measurable set. The remaining
cost is the maximum of the integrand times the exceptional probability.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {m : Fin k → ℝ} {v w : Fin k → ℝ≥0}
  {S : Set (Fin k → ℝ)} {A M : ℝ}

theorem normalProduct_setIntegral (m : Fin k → ℝ) (hv : ∀ i, 0 < v i)
    (F : (Fin k → ℝ) → ℝ) (hs : MeasurableSet S) :
    ∫ z in S, F z ∂normalProduct m v = ∫ z in S, normalDensity m v z * F z := by
  rw [normalProduct_eq_withDensity m hv,setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_normalDensity m v).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) F hs]
  simp only [ENNReal.toReal_ofReal (normalDensity_nonneg _ _ _),smul_eq_mul]

theorem moment_compare_set (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hs : MeasurableSet S) (ha : 0 ≤ A)
    (hr : ∀ z ∈ S, normalDensity 0 w z ≤ A * normalDensity m v z)
    (F : (Fin k → ℝ) → ℝ) (hF : Measurable F) (hf : ∀ z, 0 ≤ F z) (hb : ∀ z, F z ≤ M) :
    (∫ z, F z ∂normalProduct 0 w) ≤
      A * (∫ z, F z ∂normalProduct m v) + M * (normalProduct 0 w).real Sᶜ := by
  have hnorm (z) : ‖F z‖ ≤ M := by simpa only [Real.norm_eq_abs,abs_of_nonneg (hf z)] using hb z
  have hi (P : Measure (Fin k → ℝ)) [IsProbabilityMeasure P] : Integrable F P :=
    (integrable_const M).mono' hF.aestronglyMeasurable (ae_of_all P hnorm)
  rw [← integral_add_compl hs (hi (normalProduct 0 w))]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (s := S) (hi (normalProduct m v)) (ae_of_all _ hf)) ha)
    rw [normalProduct_setIntegral 0 hw F hs,normalProduct_setIntegral m hv F hs,
      ← integral_const_mul]
    refine setIntegral_mono_on
      ((normalDensity_integrable 0 hw).mul_bdd hF.aestronglyMeasurable
        (ae_of_all _ hnorm)).integrableOn
      (((normalDensity_integrable m hv).mul_bdd hF.aestronglyMeasurable
        (ae_of_all _ hnorm)).const_mul A).integrableOn hs ?_
    intro z hz
    exact (mul_le_mul_of_nonneg_right (hr z hz) (hf z)).trans_eq (mul_assoc _ _ _)
  · refine (integral_mono (hi (normalProduct 0 w)).integrableOn
      (integrable_const M) hb).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,mul_comm]

end OracleCount.GridCone
