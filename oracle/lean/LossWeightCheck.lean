import LossWeight.Main
import FewKnots.Main
import Mathlib.Tactic

/-! Audit of the oracle and the budget for the loss ∫ v (H - f)². Run with
`lake env lean oracle/lean/LossWeightCheck.lean`. The examples use the density 1/2 + x. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.LossWeight OracleCount.GeneralPilot OracleCount.SharpRisk
open OracleCount.EdgePlaces OracleCount.Budget
open scoped Topology ENNReal
noncomputable section

#print axioms oracle_weighted
#print axioms budget_weighted
#print axioms lossW_chi
#print axioms theta_pos
#print axioms chi_oracle
#print axioms chi_budget
#print axioms chi_budget_value
#print axioms chi_share

theorem ramp_pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < density x := fun x hx => by
  unfold density; linarith [hx.1]

theorem ramp_theta (x : ℝ) : theta density x = (1/(1/2 + x))^(1/3:ℝ) := by
  have : HasDerivAt density 1 x := by
    unfold density; simpa using (hasDerivAt_id x).const_add (1/2:ℝ)
  rw [theta, this.deriv, density]; norm_num

theorem ramp_length : 0 < ∫ x in (0:ℝ)..1, theta density x := by
  have hc := (theta_int density_h1 ramp_pos)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hc) (fun x hx => ?_) one_pos
  rw [ramp_theta]
  have := hx.1; positivity

/-- For 1/2 + x and the loss ∫ (H - f)²/f the best loss tends to C ∫ (1/2 + x)^(-1/3) > 0. -/
example : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleW (fun x => 1 / density x) density X
      ∂GeneralPilot.sampleLaw density n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (1/(1/2 + x))^(1/3:ℝ))) ∧
    0 < sharpC * ∫ x in (0:ℝ)..1, (1/(1/2 + x))^(1/3:ℝ) := by
  have h1 := (chi_oracle density_h1 ramp_pos).1
  have h2 := mul_pos sharpC_pos ramp_length
  simp only [ramp_theta] at h1 h2
  exact ⟨h1, h2⟩

/-- For 1/2 + x and the loss ∫ (H - f)²/f a constant number of bins per natural length is best. -/
example {l : ℝ} (hl : 0 < l) (r : ℝ → ℝ) (hr : Share density l r) :
    ∫⁻ x, ENNReal.ofReal (theta density x) * freeE (l / ∫ x in (0:ℝ)..1, theta density x) ∂unitVol ≤
      ∫⁻ x, ENNReal.ofReal (theta density x) * freeE (r x) ∂unitVol := by
  obtain ⟨_, h1, h2⟩ := chi_share density_h1 ramp_pos hl ramp_length
  exact h1.trans_le (h2 r hr)

/-- The weight v = 1 gives back the oracle for squared error. -/
example {f : ℝ → ℝ} {n : ℕ} (X : Fin n → ℝ) : oracleW (fun _ => 1) f X = oracleLoss f X := by
  simp only [oracleW, lossW, one_mul]; rfl
