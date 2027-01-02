module

public import FixedBin.Scale
public import FixedBin.Geometry
public import FixedBin.Empirical
public import Penalised.EmpiricalKMT

/-! Deterministic conditions on a coupled sample and path.
See oracle/note/fixed-bin/README.md, “Proof order and local tools”. -/
open Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

def radius (n : ℕ) (s : ℝ) := scale n (order s)

/-- An envelope on both sides and a profitable displacement to the right.
Each center uses its own spatial and vertical units. -/
structure Window (a L r : ℝ) (v : ℝ≥0) (W : ℝ≥0 → ℝ) : Prop where
  cap : ∀ t : ℝ≥0, |W t - W v| ≤ √r * (a + L * (|(t:ℝ)-(v:ℝ)| / r))
  dip : ∃ u : ℝ≥0, (u:ℝ) ≤ 1 ∧ √r * (100*a + 500*(u:ℝ)) < W v - W (v + r.toNNReal*u)

/-- The same sample and Brownian motion must work at both centers. -/
structure Good {n : ℕ} (A K a L : ℝ) (X : Fin n → ℝ) (W : ℝ≥0 → ℝ) : Prop where
  bounded : ∀ t : ℝ≥0, (t:ℝ) ≤ 1 → |W t| ≤ K
  kmt : ∀ t ∈ cuts, |(n:ℝ)*(leftCDF X t - F t) - √(n:ℝ)*Penalised.bridgeAt W (F t)| ≤ A * log n
  window : ∀ s : ℝ, s = first ∨ s = second → Window a L (radius n s) (F s).toNNReal W

end OracleCount.FixedBin
