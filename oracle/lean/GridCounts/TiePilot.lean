module
public import GridCounts.CostSlope
public import GridCounts.CostGrid

/-! # Slope assumptions for the near-tie comparison

For oracle/notes/ratio-one-general.md, §§1 and 5, Step 3a(e).
The exceptional set U controls both slopes. Outside U the count
comparison can afford a second exceptional set V on which the pilot
slope varies too much within a window.
-/

open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

def TieSlopes (f : ℝ → ℝ) (n : ℕ) (l r x D ω δ : ℝ) (g : (Fin n → ℝ) → ℝ → ℝ)
    (S : (Fin n → ℝ) → ℝ) : Prop :=
  Measurable S ∧ ∃ U V : Set (Fin n → ℝ), MeasurableSet U ∧ MeasurableSet V ∧
    (iidLaw (densLaw f) n).real U ≤ 8/(n:ℝ) ∧ (iidLaw (densLaw f) n).real V ≤ δ ∧
    ∀ X ∉ U, BoundedSlope l r D (g X) ∧ BoundedSlope l r D (stepLine f x (S X)) ∧
      (X ∉ V → BoundedSlope l r ω (g X - stepLine f x (S X)))

/-- Theorem 1's scaled oscillation converges to zero in probability. -/
def TieOscillation (f : ℝ → ℝ) (b G : ℕ → ℝ) (ζ R : ℝ) : Prop :=
  ∀ η > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
    ∃ V : Set (Fin n → ℝ), MeasurableSet V ∧ (iidLaw (densLaw f) n).real V ≤ δ ∧
      ∀ X ∉ V, ∀ x ∈ Icc ζ (1-ζ), ∀ y ∈ Icc ζ (1-ζ), cubeTime n*|x-y| ≤ 2*R →
        (G n/cubeTime n)^((17:ℝ)/5) *
          |deriv (kernelPilot (b n) X) x - deriv (kernelPilot (b n) X) y| ≤ η

/-- The deterministic oscillation assumption at the same scale. -/
def TieFixedOscillation (g : ℕ → ℝ → ℝ) (G : ℕ → ℝ) (ζ R : ℝ) : Prop :=
  ∀ η > (0:ℝ), ∀ᶠ n in atTop,
    ∀ x ∈ Icc ζ (1-ζ), ∀ y ∈ Icc ζ (1-ζ), cubeTime n*|x-y| ≤ 2*R →
      (G n/cubeTime n)^((17:ℝ)/5) * |deriv (g n) x - deriv (g n) y| ≤ η

end OracleCount.GridCone
