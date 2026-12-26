module

public import Count.FreeCounts

/-! Minimum-width partitions and empirical comparisons in total-score units. -/

@[expose] public section
noncomputable section
namespace OracleCount.Penalised

def Valid (w : ℝ) (B : Bins) : Prop :=
  FreePartition B ∧ ∀ e ∈ B, w ≤ e.2 - e.1

def Refines (C B : Bins) : Prop :=
  ∀ e ∈ C, ∃ b ∈ B, b.1 ≤ e.1 ∧ e.2 ≤ b.2

/-- Compare directly against all feasible alternatives. The supremum need not be attained. -/
structure NearMax (w δ : ℝ) (score : Bins → ℝ) (B : Bins) : Prop where
  valid : Valid w B
  bound : ∀ C, Valid w C → score C ≤ score B + δ

variable {n : ℕ}

/-- Integrated square of the empirical histogram. -/
def energy (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, (e.2 - e.1) * sampleHeight X e.1 e.2 ^ 2

/-- Empirical variance weight. Empty bins have zero weight. -/
def weight (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, sampleHeight X e.1 e.2 * (1 - sampleMass X e.1 e.2)

/-- Least-squares score up to an additive constant independent of the cuts. -/
def lsScore (X : Fin n → ℝ) (price : ℝ) (B : Bins) : ℝ :=
  n * energy X B - price * weight X B

def ise (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, ∫ x in e.1..e.2, (f x - sampleHeight X e.1 e.2)^2

end OracleCount.Penalised
