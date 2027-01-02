module
public import GridCounts.CostEvent
public import GridCounts.PathPilot
public import GridCounts.CostVisitMoment
import Mathlib.Tactic

/-! # The reflected pilot and Gaussian comparison on a window

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1). One law
supplies both (4.1) and the cost comparison. The random factor is
a function of the sample alone and has bounded second moment.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

def CostWindow (f : ℝ → ℝ) (n : ℕ) (b G a ζ x l r β₀ C D A H B ε : ℝ) : Prop :=
  let T := cubeTime n
  let K := stepBudget n T G a l r D β₀
  Integrable (fun X => K X ^ 2) (iidLaw (densLaw f) n) ∧
  (∫ X, K X ^ 2 ∂iidLaw (densLaw f) n) ≤ B ∧
  ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
    StrongWindow f n l r C ε ε J ∧
    (∀ χ, LocalCutoff ζ x χ → WindowAgreement f n l r ε J (cutSlope χ b x)) ∧
    ∃ E, MeasurableSet E ∧ (stepData f n J).real E ≤ ε ∧
      ∀ z : (Fin n → ℝ) × WindowPath l r, z ∉ E → ∀ χ, LocalCutoff ζ x χ →
        StepWindow n T G a l r β₀ H (K z.1) (log (n:ℝ)/T) (stepOmega A n)
          (leftCDF z.1) (stepGaussian f T z.2) (kernelPilot b z.1)
          (stepLine f x (cutSlope χ b x z.1))

/-- One threshold for every admissible window and grid origin.
The probability bound applies separately to each such choice. -/
def ReflectedCost (f : ℝ → ℝ) (b G : ℕ → ℝ) (ζ R β₀ : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ D ≥ (0:ℝ), ∃ A ≥ (0:ℝ), ∃ H > (0:ℝ), ∃ B ≥ (0:ℝ),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ {a x l r : ℝ},
      x ∈ Icc ζ (1-ζ) → ζ ≤ l → l < r → r ≤ 1-ζ →
      x-R/cubeTime n ≤ l → r ≤ x+R/cubeTime n →
        CostWindow f n (b n) (G n) a ζ x l r β₀ C D A H B ε

end OracleCount.GridCone
