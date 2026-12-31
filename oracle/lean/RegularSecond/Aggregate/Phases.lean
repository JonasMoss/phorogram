module

public import RegularSecond.Origins.Main

/-! # Eight phases on the full line

The rule with the eight origins p/(8m), p = 0, …, 7, for the grids of width 1/m. It is the rule of
`Origins` with `edge` as the list of origins, and all proofs are those for finitely many origins. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open Anchored LineSpline

variable {n : ℕ} {f v f' : ℝ → ℝ} {C : ℝ}

def edge (m : ℕ) (p : Fin 8) : ℝ := (p.val : ℝ) / 8 / m

theorem edge_zero (m : ℕ) : edge m 0 = 0 := by simp [edge]

abbrev score (m : ℕ) (X : Fin n → ℝ) (p : Fin 8) : ℝ := Origins.score edge m X p

/-- The first best phase for count m. -/
abbrev phase (m : ℕ) (X : Fin n → ℝ) : Fin 8 := Origins.phase edge m X

/-- The count that the rule picks. -/
abbrev pick (X : Fin n → ℝ) := Origins.pick edge X

/-- The loss of the grid that the rule picks. -/
abbrev selected (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := Origins.selected edge f X

/-- The residual of the score, for the pilot with multiplier a. -/
abbrev errorAt (f : ℝ → ℝ) (a : ℝ) (X : Fin n → ℝ) (m : ℕ) (p : Fin 8) := Origins.errorAt edge f a X m p

/-- All grids of width 1/m with one of the eight phases. -/
abbrev eightGrids := Origins.grids edge

theorem eight_covers : Origins.Covers edge eightGrids := Origins.grids_covers edge

theorem eight_integrable (hf : LineH1 univ f f') (n : ℕ) :
    Integrable (bestLoss eightGrids f (n := n)) (sampleLaw f n) := Origins.best_integrable edge hf n

/-- The joint empirical choice of count and phase on ℝ attains the full
leading expected gain against all positive widths and arbitrary origins. -/
theorem eight_phase (hf : LineH1 univ f f') (hs : HalfSmooth univ f') (hm : LogMoment f (1/4)) :
    Tendsto (fun n => (∫ X, selected f X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) ∧
    Tendsto (fun n => (bestRisk freeGrids f n -
      ∫ X, selected f X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 1) :=
  Origins.free_origins edge edge_zero hf hs hm

/-- No log moment is needed against hindsight over all integer counts
and eight phases. The gain also holds against unrestricted fixed risk. -/
theorem eight_phase_discrete (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    Tendsto (fun n => (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) ∧
    Tendsto (fun n => (bestRisk freeGrids f n - ∫ X, selected f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 1) ∧
    Tendsto (fun n => gain eightGrids f n / lineScale f f' n) atTop (𝓝 1) :=
  have h := Origins.finite_origins edge edge_zero hf hs
  ⟨h.1, h.2.1, Origins.family_gain edge edge_zero hf hs⟩

end OracleCount.RegularSecond.Aggregate.Phases
