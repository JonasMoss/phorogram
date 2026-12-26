module

public import RegularSecond.Basic

/-! # The target statements

`threshold_upper` and `threshold_sharp` are the statements to prove. They are definitions here, so
nothing in this file is claimed. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- A density on ℝ in H¹(ℝ) with weak derivative f'. -/
structure Density (f f' : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  mass : ∫ x, f x = 1
  sq : MemLp f 2 volume
  slope : MemLp f' 2 volume
  ftc : ∀ x y, f y - f x = ∫ t in x..y, f' t

/-- $\mathbb E(\log^+|X|)^\theta<\infty$. -/
def LogMoment (f : ℝ → ℝ) (θ : ℝ) : Prop := Integrable fun x => posLog |x| ^ θ * f x

/-- Allowed grids (h, a): any origin, or origin 0. -/
def freeGrids : Set (ℝ × ℝ) := {G | 0 < G.1}
def fixedGrids : Set (ℝ × ℝ) := {G | 0 < G.1 ∧ G.2 = 0}

/-- The loss of the best grid in 𝒢 for this sample. -/
def bestLoss {n : ℕ} (𝒢 : Set (ℝ × ℝ)) (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  ⨅ G : 𝒢, loss f G.1.1 G.1.2 X

/-- The least risk of a grid in 𝒢 fixed in advance. -/
def bestRisk (𝒢 : Set (ℝ × ℝ)) (f : ℝ → ℝ) (n : ℕ) : ℝ := ⨅ G : 𝒢, risk f n G.1.1 G.1.2

/-- What hindsight is worth, $\Gamma_n$. -/
def gain (𝒢 : Set (ℝ × ℝ)) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  bestRisk 𝒢 f n - ∫ X, bestLoss 𝒢 f X ∂sampleLaw f n

/-- The scale $n^{-5/6}\sqrt{\log n}$. -/
def scale (n : ℕ) : ℝ := (n:ℝ) ^ (-(5/6) : ℝ) * √(log n)

/-- A log-moment of order 1/4 caps the gain at the scale, for each kind of grid. The best loss is
measurable, so that `gain` means what it says. -/
def ThresholdUpper : Prop := ∀ f f' : ℝ → ℝ, Density f f' → LogMoment f (1/4) →
  ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))),
    (∀ n, AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n)) ∧
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, gain 𝒢 f n ≤ C * scale n

/-- No smaller order suffices, already for densities on [0,∞). -/
def ThresholdSharp : Prop := ∀ θ < (1/4 : ℝ), 0 < θ → ∃ f f' : ℝ → ℝ, Density f f' ∧
  (∀ x ≤ 0, f x = 0) ∧ LogMoment f θ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))),
      (∀ n, AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n)) ∧
      ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (-(5/6) + c) ≤ gain 𝒢 f n

end OracleCount.RegularSecond
