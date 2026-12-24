module
public import StepCounts.Bound

open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

/-- Occupied bins wholly contained in the specified interval. -/
def occupied {n : ℕ} (X : Fin n → ℝ) (B : Bins) (u v : ℝ) : ℕ :=
  (B.filter fun e => u ≤ e.1 ∧ e.2 ≤ v ∧ sampleMass X e.1 e.2 ≠ 0).card

end OracleCount.HaarRisk
