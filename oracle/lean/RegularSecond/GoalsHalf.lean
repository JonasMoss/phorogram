module

public import RegularSecond.Goals

/-! # The target statements for $H^{3/2}$

The order of the log-moment drops from 1/4 to 1/6. As in `Goals`, these are definitions and
nothing is claimed. -/

open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- A density in $H^{3/2}(\mathbb R)$: the slope has a finite Gagliardo seminorm of order 1/2. -/
structure DensityHalf (f f' : ℝ → ℝ) : Prop extends Density f f' where
  half : Integrable fun p : ℝ × ℝ => ((f' p.1 - f' p.2) / (p.1 - p.2)) ^ 2

def ThresholdUpperHalf : Prop := ∀ f f' : ℝ → ℝ, DensityHalf f f' → LogMoment f (1/6) →
  ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))),
    (∀ n, AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n)) ∧
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, gain 𝒢 f n ≤ C * scale n

def ThresholdSharpHalf : Prop := ∀ θ < (1/6 : ℝ), 0 < θ → ∃ f f' : ℝ → ℝ, DensityHalf f f' ∧
  (∀ x ≤ 0, f x = 0) ∧ LogMoment f θ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))),
      (∀ n, AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n)) ∧
      ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (-(5/6) + c) ≤ gain 𝒢 f n

end OracleCount.RegularSecond
