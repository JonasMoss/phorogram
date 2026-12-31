import StringEnds.Examples

/-! Audit of the failures of the taut string for steep ends and wide tubes. Run with
`lake env lean oracle/lean/StringEndsCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.StringEnds OracleCount.TautString
open scoped Topology ENNReal

#print axioms end_steep
#print axioms end_loss
#print axioms end_risk
#print axioms risk_infinite
#print axioms strings_exist
#print axioms steep_end
#print axioms wide_tube

/-- The radius n^(-1/4) is too large for the density (7/4)(1-x)^(3/4). -/
example : H1Density (pow (3/4)) ∧ PiecewiseMonotone (pow (3/4)) ∧ Fails (pow (3/4)) (1/4) := by
  have h := wide_tube (γ := 1/4) (by norm_num) (by norm_num)
  rwa [show (1:ℝ) - 1/4 = 3/4 by norm_num] at h

/-- The radius n^(-1/2) fails for the density (5/4)(1-x)^(1/4), which is not in H¹[0,1]. -/
example : Fails (pow (1/4)) (1/2) := (steep_end (by norm_num) (by norm_num)).2.2

/-- The failures are about strings that exist. -/
example : ∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂GeneralPilot.sampleLaw (pow (1/4)) n,
      IsString X ((n:ℝ)^(-(1/2):ℝ)) (B n X) (v n X) :=
  strings_exist (by norm_num) (by norm_num)
