module
public import GridCounts.CostReflected
import Mathlib.Tactic

/-! # Choosing the count tolerance before observing the sample

For oracle/notes/ratio-one-general.md, §5, Steps 3a and 3b.
Pay a second failure probability to replace the random count factor
in (5.1) by a fixed number, uniformly over windows.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ}
  {b G a ζ x l r β₀ C D A H B ε U : ℝ}

theorem CostWindow.tight (h : CostWindow f n b G a ζ x l r β₀ C D A H B ε)
    (ht : 0 < cubeTime n) (hL : 1 ≤ G/cubeTime n)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hU : 0 < U) (hB : B ≤ U^2*ε) :
    let T := cubeTime n
    ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
      StrongWindow f n l r C ε ε J ∧
      (∀ χ, LocalCutoff ζ x χ → WindowAgreement f n l r ε J (cutSlope χ b x)) ∧
      ∃ E, MeasurableSet E ∧ (stepData f n J).real E ≤ 2*ε ∧
        ∀ z : (Fin n → ℝ) × WindowPath l r, z ∉ E → ∀ χ, LocalCutoff ζ x χ →
          StepWindow n T G a l r β₀ H U (log (n:ℝ)/T) (stepOmega A n)
            (leftCDF z.1) (stepGaussian f T z.2) (kernelPilot b z.1)
            (stepLine f x (cutSlope χ b x z.1)) := by
  intro T
  obtain ⟨hi,hb,J,hJ,hj,hag,E,hE,he,hw⟩ := h
  let K := stepBudget n T G a l r D β₀
  let μ := iidLaw (densLaw f) n
  let V := {X : Fin n → ℝ | U^2 ≤ K X ^ 2}
  have hG := ht.trans_le ((one_le_div ht).mp hL)
  have hK : Measurable K := measurable_stepBudget hG
  have hv : MeasurableSet V := measurableSet_le measurable_const (by fun_prop)
  have hμ : μ.real V ≤ ε := by
    apply le_of_mul_le_mul_left _ (show 0 < U^2 by positivity)
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun X => sq_nonneg (K X)) hi (U^2)).trans (hb.trans hB)
  refine ⟨J,hJ,hj,hag,E ∪ Prod.fst ⁻¹' V,hE.union (hv.preimage measurable_fst),?_,?_⟩
  · rw [two_mul]
    refine (measureReal_union_le _ _).trans (add_le_add he ?_)
    rw [← map_measureReal_apply measurable_fst hv,← Measure.fst,stepData_fst]
    exact hμ
  · intro z hz χ hχ β y k hβ hl hr hy
    have hk : K z.1 ≤ U := by
      have hlt : K z.1 ^ 2 < U^2 := lt_of_not_ge fun h => hz (Or.inr h)
      nlinarith
    have hu := div_nonneg (log_natCast_nonneg n) ht.le
    obtain ⟨h₁,h₂⟩ := hw z (fun h => hz (Or.inl h)) χ hχ hβ hl hr hy
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hk (by norm_num)),h₂.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hH)
        (stepRate_nonneg hL hu (stepOmega_nonneg hA n)))⟩

end OracleCount.GridCone
