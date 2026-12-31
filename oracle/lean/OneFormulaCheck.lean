import OneFormula.Main
import Mathlib.Tactic

/-! Audit of the limits written as one formula. Run with
`lake env lean oracle/lean/OneFormulaCheck.lean`. The examples use the density 1/2 + x, which has no
flat piece. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.OneFormula OracleCount.GridGeneral OracleCount.GeneralPilot
  OracleCount.SharpRisk
open scoped Topology
noncomputable section

#print axioms one_formula
#print axioms one_formula_free
#print axioms formula_const
#print axioms free_oracle
#print axioms best_fixed
#print axioms taut_string
#print axioms fixed_bins
#print axioms allowed_edges
#print axioms priced_bins
#print axioms priced_runs
#print axioms bin_budget
#print axioms run_budget
#print axioms width_constant
#print axioms least_width

theorem ramp_flat : flat density = ∅ := by
  ext x
  have : deriv density x = 1 := ((hasDerivAt_id x).const_add (1/2)).deriv
  simp [flat, this]

/-- Equal bins, x n^(1/3) of them. -/
example {x : ℝ} (hx : 0 < x) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss density X (FixedPlaces.binsOf (FixedPlaces.evenPoint (K n)) (K n))
        ∂sampleLaw density n) atTop
      (𝓝 (formula density (fun r => r + 1/(12*r^2)) (fun y => x * 1 / EdgePlaces.theta density y))) := by
  simpa [ramp_flat] using fixed_bins density_h1 one_pos uniform_placement hx
    (q := FixedPlaces.evenPoint) (fun K hK => FixedPlaces.even_placed hK) hK

/-- An equal grid of allowed edges, l n^(1/3) cells. -/
example {l : ℝ} (hl : 0 < l) {G : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, knotLoss density X (placed (fun _ => 1) (G n)) ∂sampleLaw density n) atTop
      (𝓝 (formula density GridGeneral.phi (fun y => l * 1 / EdgePlaces.theta density y))) :=
  allowed_edges density_h1 one_pos hl uniform_placement hG

/-- Least width and price. The rule of the entry satisfies the hypotheses of `least_width`. -/
example {c p : ℝ} {w : ℕ → ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * Penalised.mise density
      (Penalised.Extreme.Fast.powerEstimator 1 w (fun _ => p) n)) atTop
      (𝓝 (formula density (fun δ => Penalised.unitRisk δ p)
        (fun y => c * EdgePlaces.theta density y))) := by
  have h := WidthPower.powerEstimator_mise_limit density_h1 (a := 1) zero_le_one one_le_two hc hp hw
  rw [width_constant density_h1 hc hp] at h
  simpa [ramp_flat] using h
